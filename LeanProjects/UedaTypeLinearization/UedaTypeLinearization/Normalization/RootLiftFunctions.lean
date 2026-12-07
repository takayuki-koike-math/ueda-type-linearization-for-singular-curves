module
public import UedaTypeLinearization.Normalization.AnalyticRootLift

/-! Actual scalar holomorphic functions extracted from continuous covering lifts. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace
open scoped Topology
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Extension

namespace PreparedModel
variable {s : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} (M : PreparedModel s Ω)

def liftFunction {U : Set ℂ} (L : C(U, RootSpace M.family)) (x : ℂ) : ℂ := by
  classical
  exact if hx : x ∈ U then (L ⟨x, hx⟩).val.2 else 0

theorem liftFunction_apply {U : Set ℂ} (L : C(U, RootSpace M.family)) (x : U) :
    M.liftFunction L x.val = (L x).val.2 := by simp only [liftFunction, dif_pos x.property]

theorem liftFunction_continuousOn {U : Set ℂ} (L : C(U, RootSpace M.family)) :
    ContinuousOn (M.liftFunction L) U := by
  rw [continuousOn_iff_continuous_restrict]
  apply ((continuous_snd.comp continuous_subtype_val).comp L.continuous).congr
  intro x
  exact (M.liftFunction_apply L x).symm

theorem liftFunction_analytic {U : Set ℂ} (hU : IsOpen U) (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f U) (hnonzero : ∀ x ∈ U, f x ≠ 0)
    (L : C(U, RootSpace M.family))
    (hlift : ∀ x : U, (rootProjection M.family (L x)).val = f x.val) :
    AnalyticOnNhd ℂ (M.liftFunction L) U := by
  apply M.analytic_root_lift U hU f _ hf (M.liftFunction_continuousOn L)
  · intro x hx
    exact ⟨hlift ⟨x, hx⟩ ▸ (L ⟨x, hx⟩).val.1.property, hnonzero x hx⟩
  · intro x hx
    have h := (L ⟨x, hx⟩).property
    change (coefficientPolynomial M.preparation.coefficient (M.preparation.degree + 1)
      (rootProjection M.family (L ⟨x, hx⟩)).val).eval (L ⟨x, hx⟩).val.2 = 0 at h
    rw [hlift, ← M.liftFunction_apply L ⟨x, hx⟩] at h
    exact h

theorem liftFunction_bound {U : Set ℂ} (L : C(U, RootSpace M.family)) (x : U) :
    ‖M.liftFunction L x.val‖ < M.preparation.fiberRadius / 2 := by
  rw [M.liftFunction_apply L x]
  exact M.root_bound _ (ball_subset_closedBall (L x).val.1.property) _ (L x).property

theorem exists_continuous_root_lift {A : Type} [TopologicalSpace A]
    [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    (f : C(A, baseDisc M.radius)) (hf : ∀ x, (f x).val ≠ 0) (a : A)
    (e : RootSpace M.family) (he : rootProjection M.family e = f a) :
    ∃! L : C(A, RootSpace M.family), L a = e ∧ rootProjection M.family ∘ L = f :=
  M.punctured_covering.existsUnique_continuousMap_lifts f he hf

end PreparedModel
end
end Ueda.Normalization
