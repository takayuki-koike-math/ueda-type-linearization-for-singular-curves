module
public import UedaTypeLinearization.Normalization.GlobalProper
public import UedaTypeLinearization.Normalization.ContinuousRoots

/-! An actual complex atlas on the global branch space. The holomorphic
compatibility of these charts is proved separately from the topology. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace Topology
open scoped Topology Manifold ContDiff
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false

instance unitDisc_nonempty : Nonempty (baseDisc 1) := ⟨⟨0,mem_ball_self (by norm_num)⟩⟩

def unitDiscInclusion : OpenPartialHomeomorph (baseDisc 1) ℂ :=
  (baseDisc 1).openPartialHomeomorphSubtypeCoe inferInstance

theorem unitDiscInclusion_source : unitDiscInclusion.source = univ := rfl
theorem unitDiscInclusion_target : unitDiscInclusion.target = ball 0 1 :=
  (baseDisc 1).openPartialHomeomorphSubtypeCoe_target _
theorem unitDiscInclusion_apply (t : baseDisc 1) : unitDiscInclusion t = t.val := rfl
theorem unitDiscInclusion_symm_apply (t : ℂ) (ht : t ∈ ball 0 1) :
    unitDiscInclusion.symm t = ⟨t,ht⟩ := by
  apply Subtype.ext
  exact unitDiscInclusion.right_inv (unitDiscInclusion_target.symm ▸ ht)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]
namespace SurfaceModel
variable {C : Set X} {p : X} (S : SurfaceModel C p)

theorem chart_branchDisc (b : S.model.BranchImage) (t : ℂ) (ht : t ∈ ball 0 1) :
    S.chart (S.branchDisc b t) = (S.model.distinctBranch b).rawParametrization t :=
  S.chart.right_inv (S.root_mem_target ((S.model.distinctBranch b).rootMap ⟨t,ht⟩))

end SurfaceModel
namespace BranchSource
variable {C : Set X} (hC : Geometry.ReducedAnalyticCurve C)

def localDiscPart (a : BranchSource C hC) : OpenPartialHomeomorph (baseDisc 1) (BranchSource C hC) :=
  (localDisc_openEmbedding hC a).toOpenPartialHomeomorph (localDisc hC a)

def discChart (a : BranchSource C hC) : OpenPartialHomeomorph (BranchSource C hC) ℂ :=
  (localDiscPart hC a).symm.trans unitDiscInclusion

theorem localDiscPart_source (a : BranchSource C hC) : (localDiscPart hC a).source = univ := rfl
theorem localDiscPart_target (a : BranchSource C hC) :
    (localDiscPart hC a).target = Set.range (localDisc hC a) :=
  (localDisc_openEmbedding hC a).toOpenPartialHomeomorph_target _

theorem discChart_source (a : BranchSource C hC) :
    (discChart hC a).source = Set.range (localDisc hC a) := by
  simp only [discChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    unitDiscInclusion_source,preimage_univ,inter_univ,localDiscPart_target]

theorem discChart_target (a : BranchSource C hC) : (discChart hC a).target = ball 0 1 := by
  simp only [discChart, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
    localDiscPart_source,preimage_univ,inter_univ,unitDiscInclusion_target]

theorem discChart_localDisc (a : BranchSource C hC) (t : baseDisc 1) :
    discChart hC a (localDisc hC a t) = t.val := by
  change ((localDiscPart hC a).symm (localDisc hC a t)).val = t.val
  exact congrArg Subtype.val ((localDisc_openEmbedding hC a).toOpenPartialHomeomorph_left_inv)

theorem discChart_symm_apply (a : BranchSource C hC) (t : ℂ) (ht : t ∈ ball 0 1) :
    (discChart hC a).symm t = localDisc hC a ⟨t,ht⟩ := by
  change localDisc hC a (unitDiscInclusion.symm t) = _
  rw [unitDiscInclusion_symm_apply t ht]

theorem discChart_center_mem (a : BranchSource C hC) : a ∈ (discChart hC a).source := by
  rw [discChart_source]
  exact localDisc_range_mem hC a

theorem discChart_center (a : BranchSource C hC) : discChart hC a a = 0 := by
  have h := discChart_localDisc hC a ⟨0,mem_ball_self (by norm_num)⟩
  rwa [localDisc_zero] at h

instance : ChartedSpace ℂ (BranchSource C hC) where
  atlas := Set.range (discChart hC)
  chartAt := discChart hC
  mem_chart_source := discChart_center_mem hC
  chart_mem_atlas a := ⟨a,rfl⟩

def ambientMap (a : BranchSource C hC) : X := (point hC a).val

theorem continuous_ambientMap : Continuous (ambientMap hC) :=
  continuous_subtype_val.comp (continuous_point hC)

theorem ambientMap_discChart_symm (a : BranchSource C hC) (t : ℂ) (ht : t ∈ ball 0 1) :
    ambientMap hC ((discChart hC a).symm t) = (curveModel C hC a.1).branchDisc a.2 t := by
  rw [discChart_symm_apply hC a t ht]
  exact congrArg Subtype.val (point_localDisc hC a ⟨t,ht⟩)

theorem ambientMap_source_mem (a x : BranchSource C hC) (hx : x ∈ (discChart hC a).source) :
    ambientMap hC x ∈ C ∩ (curveModel C hC a.1).domain := by
  rw [discChart_source] at hx
  obtain ⟨t,rfl⟩ := hx
  exact localDisc_base_mem hC a t

theorem chart_projection (a x : BranchSource C hC) (hx : x ∈ (discChart hC a).source) :
    ((curveModel C hC a.1).chart (ambientMap hC x)).1 =
      (curveModel C hC a.1).model.radius * (discChart hC a x) ^
        ((curveModel C hC a.1).model.distinctBranch a.2).period := by
  rw [discChart_source] at hx
  obtain ⟨t,rfl⟩ := hx
  rw [discChart_localDisc]
  change ((curveModel C hC a.1).chart ((point hC (localDisc hC a t)).val)).1 = _
  rw [point_localDisc]
  exact congrArg Prod.fst ((curveModel C hC a.1).chart_branchDisc a.2 t.val t.property)

end BranchSource
end
end Ueda.Normalization
