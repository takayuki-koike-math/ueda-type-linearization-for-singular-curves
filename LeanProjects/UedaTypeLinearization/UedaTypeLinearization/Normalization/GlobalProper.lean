module
public import UedaTypeLinearization.Normalization.GlobalBranchTopology

/-! The global branch map is proper. Closedness is proved locally using the
already constructed finite proper disc maps; compact fibers are proved finite. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace Topology
open scoped Topology Manifold ContDiff
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]
namespace BranchSource
variable {C : Set X} (hC : Geometry.ReducedAnalyticCurve C)

def localUnion (p : C) : (curveModel C hC p).model.SeparatedDiscSource → BranchSource C hC :=
  fun z => localDisc hC ⟨p,z.1⟩ z.2

theorem localUnion_continuous (p : C) : Continuous (localUnion hC p) :=
  continuous_sigma (fun b => continuous_localDisc hC ⟨p,b⟩)

theorem point_localUnion (p : C) (z : (curveModel C hC p).model.SeparatedDiscSource) :
    point hC (localUnion hC p z) =
      (curveModel C hC p).curveInclusion ((curveModel C hC p).separatedMap z) :=
  point_localDisc hC ⟨p,z.1⟩ z.2

theorem point_closedMap : IsClosedMap (point hC : BranchSource C hC → C) := by
  intro A hA
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  let S := curveModel C hC p
  let K := S.separatedMap '' (localUnion hC p ⁻¹' A)
  have hK : IsClosed K := S.separatedMap_proper.isClosedMap _
    (hA.preimage (localUnion_continuous hC p))
  let W : Set C := S.curveInclusion '' Kᶜ
  have hW : IsOpen W := S.curveInclusion_openEmbedding.isOpenMap _ hK.isOpen_compl
  have hpW : p ∈ W := by
    let q : ↥(C ∩ S.domain) := ⟨p.val,p.property,S.center_mem_domain⟩
    refine ⟨q, ?_, rfl⟩
    rintro ⟨z,hz,he⟩
    apply hp
    refine ⟨localUnion hC p z,hz, ?_⟩
    rw [point_localUnion,he]
    rfl
  have hsub : W ⊆ (point hC '' A)ᶜ := by
    rintro q ⟨w,hw,rfl⟩ ⟨a,ha,he⟩
    have haD : (point hC a).val ∈ S.domain := by
      rw [he]
      exact w.property.2
    obtain ⟨b,t,ht⟩ := exists_localDisc_of_point_mem hC p a haD
    let z : S.model.SeparatedDiscSource := ⟨b,t⟩
    apply hw
    refine ⟨z, ?_, ?_⟩
    · change localDisc hC ⟨p,b⟩ t ∈ A
      rw [ht]
      exact ha
    · apply S.curveInclusion_openEmbedding.injective
      rw [← point_localUnion]
      change point hC (localDisc hC ⟨p,b⟩ t) = S.curveInclusion w
      rw [ht]
      exact he
  exact Filter.mem_of_superset (hW.mem_nhds hpW) hsub

theorem point_proper : IsProperMap (point hC : BranchSource C hC → C) :=
  isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨continuous_point hC,point_closedMap hC,fun p => (point_finite_fibres hC p).isCompact⟩

end BranchSource
end
end Ueda.Normalization
