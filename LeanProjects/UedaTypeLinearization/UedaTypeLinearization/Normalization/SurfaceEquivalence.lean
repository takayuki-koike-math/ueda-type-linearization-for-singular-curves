module
public import UedaTypeLinearization.Normalization.SurfaceModel

/-! The prepared root space is homeomorphic to the actual local curve, with
the two maps written explicitly in the centered surface chart. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace Topology
open scoped Topology Manifold ContDiff
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Extension
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]
namespace SurfaceModel
variable {C : Set X} {p : X} (S : SurfaceModel C p)

def fromRoot (e : RootSpace S.model.family) : ↥(C ∩ S.domain) :=
  ⟨S.chart.symm (rootPoint e), S.inverse_root_mem e⟩

def toRoot (q : ↥(C ∩ S.domain)) : RootSpace S.model.family :=
  ⟨(⟨(S.chart q.val).1, q.property.2.2.1⟩, (S.chart q.val).2), S.polynomial_zero q.val q.property⟩

theorem fromRoot_toRoot (q : ↥(C ∩ S.domain)) : S.fromRoot (S.toRoot q) = q :=
  Subtype.ext (S.chart.left_inv q.property.2.1)

theorem toRoot_fromRoot (e : RootSpace S.model.family) : S.toRoot (S.fromRoot e) = e := by
  apply Subtype.ext
  have h := S.chart.right_inv (S.root_mem_target e)
  exact Prod.ext (Subtype.ext (congrArg (fun q : ℂ × ℂ => q.1) h))
    (congrArg (fun q : ℂ × ℂ => q.2) h)

theorem continuous_fromRoot : Continuous S.fromRoot := by
  have hc : Continuous (fun e : RootSpace S.model.family => S.chart.symm (rootPoint e)) :=
    S.chart.continuousOn_symm.comp_continuous
      (continuous_rootPoint _ _) S.root_mem_target
  exact hc.subtype_mk _

theorem continuous_toRoot : Continuous S.toRoot := by
  have hc : Continuous (fun q : ↥(C ∩ S.domain) => S.chart q.val) :=
    S.chart.continuousOn.comp_continuous continuous_subtypeVal (fun q => q.property.2.1)
  exact ((hc.fst.subtype_mk (fun q => q.property.2.2.1)).prodMk hc.snd).subtype_mk _

def rootHomeomorph : RootSpace S.model.family ≃ₜ ↥(C ∩ S.domain) where
  toFun := S.fromRoot
  invFun := S.toRoot
  left_inv := S.toRoot_fromRoot
  right_inv := S.fromRoot_toRoot
  continuous_toFun := S.continuous_fromRoot
  continuous_invFun := S.continuous_toRoot

theorem locallyPathConnected_domain : LocallyPathConnectedSpace ↥(C ∩ S.domain) := by
  letI := S.model.locallyPathConnected_rootSpace
  exact S.rootHomeomorph.locallyPathConnectedSpace

def disc (j : S.model.BranchIndex) (t : ℂ) : X :=
  (centeredSurfaceChart p).symm ((S.model.primitiveBranch j).parametrization t)

theorem disc_zero (j : S.model.BranchIndex) : S.disc j 0 = p := by
  rw [disc, (S.model.primitiveBranch j).parametrization_zero, centeredSurfaceChart_inverse_zero]

theorem disc_holomorphic (j : S.model.BranchIndex) :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ (S.disc j) (ball 0 1) :=
  (contMDiffOn_centeredSurfaceChart_symm p).comp
    ((S.model.primitiveBranch j).parametrization_analytic.contDiffOn isOpen_ball.uniqueDiffOn).contMDiffOn
    (fun t ht => ((S.model.primitiveBranch j).parametrization_in_curve t ht).1.1)

theorem disc_eq_fromRoot (j : S.model.BranchIndex) (t : baseDisc 1) :
    S.disc j t.val = (S.fromRoot ((S.model.primitiveBranch j).rootMap t)).val := rfl

theorem disc_mem (j : S.model.BranchIndex) (t : ℂ) (ht : t ∈ ball 0 1) :
    S.disc j t ∈ C ∩ S.domain := (S.fromRoot ((S.model.primitiveBranch j).rootMap ⟨t, ht⟩)).property

theorem discs_cover (q : ↥(C ∩ S.domain)) :
    ∃ (j : S.model.BranchIndex) (t : ℂ), t ∈ ball 0 1 ∧ S.disc j t = q.val := by
  obtain ⟨⟨j, t⟩, he⟩ := S.model.discMap_surjective (S.toRoot q)
  refine ⟨j, t.val, t.property, ?_⟩
  rw [S.disc_eq_fromRoot]
  change (S.fromRoot (S.model.discMap ⟨j, t⟩)).val = q.val
  rw [he, S.fromRoot_toRoot]

theorem disc_injective (j : S.model.BranchIndex) : Set.InjOn (S.disc j) (ball 0 1) := by
  intro t ht u hu he
  have he' : S.fromRoot ((S.model.primitiveBranch j).rootMap ⟨t, ht⟩) =
      S.fromRoot ((S.model.primitiveBranch j).rootMap ⟨u, hu⟩) := Subtype.ext he
  have hroot := S.rootHomeomorph.injective he'
  exact congrArg Subtype.val ((S.model.primitiveBranch j).rootMap_injective
    (S.model.branch j).primitive_isPrimitive hroot)

end SurfaceModel
end
end Ueda.Normalization
