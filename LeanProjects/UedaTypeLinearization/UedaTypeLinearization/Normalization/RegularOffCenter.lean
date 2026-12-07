module
public import UedaTypeLinearization.Normalization.TransversePrime

/-! Prepared neighborhoods have no other singular points. Consequently every
point away from the center has a unique normalization branch. -/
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

theorem chart_inverse_holomorphic :
    ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ S.chart.symm S.chart.target := by
  exact (contMDiffOn_centeredSurfaceChart_symm p).comp
    S.model.preparation.coordinateChange.contDiff.contMDiff.contMDiffOn (fun _ h => h.2)

theorem polynomial_zero_iff (q : X) (hq : q ∈ S.domain) :
    (coefficientPolynomial S.model.preparation.coefficient (S.model.preparation.degree+1)
      (S.chart q).1).eval (S.chart q).2 = 0 ↔ q ∈ C := by
  constructor
  · intro hz
    apply (S.zero_iff q (S.domain_subset hq)).mp
    rw [← S.equation_chart q hq.1, S.model.preparation.factorization _ (S.chart_in_preparation q hq)]
    exact mul_eq_zero.mpr (Or.inr hz)
  · exact fun hC => S.polynomial_zero q ⟨hC,hq⟩

theorem chart_first_ne_zero (q : X) (hq : q ∈ C ∩ S.domain) (hne : q ≠ p) : (S.chart q).1 ≠ 0 := by
  intro hz
  have hroot : S.toRoot ⟨q,hq⟩ = S.model.origin :=
    S.model.central_fibre (S.toRoot ⟨q,hq⟩) (Subtype.ext hz)
  have he := congrArg (fun e => (S.fromRoot e).val) hroot
  rw [S.fromRoot_toRoot, S.fromRoot_origin] at he
  exact hne he

theorem regular_off_center (q : X) (hq : q ∈ C ∩ S.domain) (hne : q ≠ p) :
    Geometry.IsRegularAt C q := by
  let V := planePolydisc S.model.radius S.model.preparation.fiberRadius
  let F : ℂ × ℂ → ℂ := fun z =>
    (coefficientPolynomial S.model.preparation.coefficient (S.model.preparation.degree+1) z.1).eval z.2
  apply Geometry.isRegularAt_of_vertical_deriv C S.chart S.chart_holomorphic
    S.chart_inverse_holomorphic V (isOpen_ball.prod isOpen_ball) F
    (analyticOnNhd_coefficientPolynomial_plane _ _ _ _ S.model.coefficient_analytic)
    (fun x hx hxV => (S.polynomial_zero_iff x ⟨hx,hxV⟩).symm)
    q hq.2.1 hq.2.2 hq.1
  change deriv (fun t =>
    (coefficientPolynomial S.model.preparation.coefficient (S.model.preparation.degree+1)
      (S.chart q).1).eval t) (S.chart q).2 ≠ 0
  rw [Polynomial.deriv]
  exact derivative_eval_ne_zero_of_separable
    (S.model.separable _ (ball_subset_closedBall hq.2.2.1) (S.chart_first_ne_zero q hq hne))
    (S.polynomial_zero q hq)

theorem prime_off_center (hC : Geometry.ReducedAnalyticCurve C)
    (q : X) (hq : q ∈ C ∩ S.domain) (hne : q ≠ p) :
    (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C q).IsPrime :=
  regular_point_prime C hC q hq.1 (S.regular_off_center q hq hne)

end SurfaceModel
end
end Ueda.Normalization
