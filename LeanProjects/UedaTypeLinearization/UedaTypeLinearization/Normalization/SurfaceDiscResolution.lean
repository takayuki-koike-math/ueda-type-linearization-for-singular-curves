module
public import UedaTypeLinearization.Normalization.SurfaceEquivalence

/-! Explicit finite proper disc presentations of actual surface curves.
Repeated branch images can remain among the finitely many discs; this is not
the branch-separated global normalization record required by C12. -/
@[expose] public section
open Set Metric Filter TopologicalSpace Topology
open scoped Topology Manifold ContDiff
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]
namespace SurfaceModel
variable {C : Set X} {p : X} (S : SurfaceModel C p)

def discMap : S.model.DiscSource → ↥(C ∩ S.domain) := S.fromRoot ∘ S.model.discMap

theorem discMap_proper : IsProperMap S.discMap :=
  S.rootHomeomorph.isProperMap.comp S.model.proper_discMap

theorem discMap_surjective : Function.Surjective S.discMap :=
  S.rootHomeomorph.surjective.comp S.model.discMap_surjective

theorem discMap_finite_fibres (q : ↥(C ∩ S.domain)) : (S.discMap ⁻¹' {q}).Finite := by
  apply (S.model.finite_discMap_fibre (S.toRoot q)).subset
  intro z hz
  have h : S.fromRoot (S.model.discMap z) = q := hz
  rw [← S.fromRoot_toRoot q] at h
  exact S.rootHomeomorph.injective h

theorem discMap_component (j : S.model.BranchIndex) (t : baseDisc 1) :
    (S.discMap ⟨j, t⟩).val = S.disc j t.val := rfl

end SurfaceModel

theorem finite_local_disc_presentation (C : Set X) (hC : Geometry.ReducedAnalyticCurve C)
    (p : X) (hp : p ∈ C) (V : Set X) (hV : IsOpen V) (hpV : p ∈ V) :
    ∃ S : SurfaceModel C p, S.ambient ⊆ V ∧ IsProperMap S.discMap ∧
      Function.Surjective S.discMap ∧ ∀ q, (S.discMap ⁻¹' {q}).Finite := by
  obtain ⟨S, hS⟩ := exists_surfaceModel_within C hC p hp V hV hpV
  exact ⟨S, hS, S.discMap_proper, S.discMap_surjective, S.discMap_finite_fibres⟩

end
end Ueda.Normalization
