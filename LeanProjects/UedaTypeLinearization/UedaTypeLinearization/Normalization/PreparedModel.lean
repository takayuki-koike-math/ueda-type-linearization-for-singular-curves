module
public import UedaTypeLinearization.Normalization.CoefficientCovering
public import UedaTypeLinearization.Analyticity.UnconditionalLocalAlgebra
public import UedaTypeLinearization.Background.ReducedWeierstrassDerived
public import UedaTypeLinearization.Background.PreparedRegularPuncture

/-! Weierstrass preparation and proved squarefreeness produce a concrete
finite projection and its punctured covering, with no normalization input. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace
open scoped Topology
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Extension

structure PreparedModel (s : ℂ × ℂ → ℂ) (Ω : Set (ℂ × ℂ)) where
  preparation : PlanePreparation s Ω
  radius : ℝ
  radius_pos : 0 < radius
  radius_lt : radius < preparation.baseRadius
  root_bound : ∀ x ∈ closedBall (0 : ℂ) radius, ∀ y,
    (coefficientPolynomial preparation.coefficient (preparation.degree + 1) x).eval y = 0 →
      ‖y‖ < preparation.fiberRadius / 2
  separable : ∀ x ∈ closedBall (0 : ℂ) radius, x ≠ 0 →
    (coefficientPolynomial preparation.coefficient (preparation.degree + 1) x).Separable

theorem exists_preparedModel (Ω : Set (ℂ × ℂ)) (hΩ : IsOpen Ω) (h0 : (0 : ℂ × ℂ) ∈ Ω)
    (s : ℂ × ℂ → ℂ) (hs : AnalyticOnNhd ℂ s Ω) (hs0 : s 0 = 0)
    (hred : NoRepeatedAnalyticFactorAt s 0) : Nonempty (PreparedModel s Ω) := by
  obtain ⟨Q⟩ := exists_planePreparation_of_reduced
    Background.planeWeierstrassPreparation_unconditional Ω hΩ h0 s hs hs0 hred
  obtain ⟨a, ha, haR, _, hsep, hbound⟩ := exists_prepared_radius_of_resultant
    Q.coefficient Q.degree Q.degree_pos Q.baseRadius Q.baseRadius_pos Q.coefficient_analytic
    Q.leading_one Q.lower_zero (Q.resultant_not_zero_germ
      Background.reducedWeierstrassSimpleFibres_proved hred)
    (Q.fiberRadius / 2) (half_pos Q.fiberRadius_pos)
  exact ⟨⟨Q, a, ha, haR, hbound, hsep⟩⟩

namespace PreparedModel
variable {s : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} (M : PreparedModel s Ω)

def family : baseDisc M.radius → ℂ[X] :=
  coefficientFamily M.preparation.coefficient M.preparation.degree M.radius

theorem coefficient_analytic (i : ℕ) (hi : i < M.preparation.degree + 1) :
    AnalyticOnNhd ℂ (fun x => M.preparation.coefficient x i) (ball 0 M.radius) :=
  (M.preparation.coefficient_analytic i hi).mono (ball_subset_ball M.radius_lt.le)

theorem leading_one (x : ℂ) (hx : x ∈ ball 0 M.radius) :
    M.preparation.coefficient x M.preparation.degree = 1 :=
  M.preparation.leading_one x (ball_subset_ball M.radius_lt.le hx)

theorem projection_proper : IsProperMap (rootProjection M.family) :=
  coefficientProjection_proper _ _ _ _ M.coefficient_analytic M.leading_one
    (fun x hx y hy => (M.root_bound x (ball_subset_closedBall hx) y hy).le)

theorem projection_surjective : Function.Surjective (rootProjection M.family) :=
  coefficientProjection_surjective _ _ M.preparation.degree_pos _ M.leading_one

theorem finite_fibres (x : baseDisc M.radius) :
    (rootProjection M.family ⁻¹' {x}).Finite :=
  finite_root_fibre _ x (coefficientFamily_ne_zero _ _ _ M.leading_one x)

theorem punctured_covering : IsCoveringMapOn (rootProjection M.family) {x | x.val ≠ 0} :=
  coefficientProjection_covering _ _ _ _ M.coefficient_analytic M.leading_one
    (fun x hx y hy => (M.root_bound x (ball_subset_closedBall hx) y hy).le) _
    (fun x hx => M.separable x.val (ball_subset_closedBall x.property) hx)

def origin : RootSpace M.family := ⟨(⟨0, mem_ball_self M.radius_pos⟩, 0), by
  change (coefficientPolynomial M.preparation.coefficient (M.preparation.degree + 1) 0).eval 0 = 0
  rw [coefficientPolynomial_central_eval M.preparation.coefficient M.preparation.degree
    (M.preparation.leading_one 0 (mem_ball_self M.preparation.baseRadius_pos))
    M.preparation.lower_zero, zero_pow (ne_of_gt M.preparation.degree_pos)]⟩

theorem central_fibre (z : RootSpace M.family)
    (hx : rootProjection M.family z = rootProjection M.family M.origin) : z = M.origin := by
  have hx0 : z.val.1.val = 0 := congrArg Subtype.val hx
  have hy : z.val.2 = 0 := by
    have hz := z.property
    change (coefficientPolynomial M.preparation.coefficient (M.preparation.degree + 1)
      z.val.1.val).eval z.val.2 = 0 at hz
    rw [hx0, coefficientPolynomial_central_eval M.preparation.coefficient M.preparation.degree
      (M.preparation.leading_one 0 (mem_ball_self M.preparation.baseRadius_pos))
      M.preparation.lower_zero] at hz
    exact eq_zero_of_pow_eq_zero hz
  exact Subtype.ext (Prod.ext hx hy)

theorem point_mem_preparation (z : RootSpace M.family) :
    rootPoint z ∈ planePolydisc M.preparation.baseRadius M.preparation.fiberRadius := by
  refine ⟨ball_subset_ball M.radius_lt.le z.val.1.property, ?_⟩
  exact mem_ball_zero_iff.mpr ((M.root_bound z.val.1.val
    (ball_subset_closedBall z.val.1.property) z.val.2 z.property).trans
      (half_lt_self M.preparation.fiberRadius_pos))

theorem ambient_point (z : RootSpace M.family) :
    M.preparation.coordinateChange (rootPoint z) ∈ Ω ∧
      s (M.preparation.coordinateChange (rootPoint z)) = 0 := by
  refine ⟨M.preparation.mapsTo (M.point_mem_preparation z), ?_⟩
  rw [M.preparation.factorization (rootPoint z) (M.point_mem_preparation z)]
  change M.preparation.unit (rootPoint z) * (M.family z.val.1).eval z.val.2 = 0
  rw [z.property, mul_zero]

end PreparedModel
end
end Ueda.Normalization
