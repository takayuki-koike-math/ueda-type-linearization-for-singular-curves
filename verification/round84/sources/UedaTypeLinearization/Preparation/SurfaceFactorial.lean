module
public import UedaTypeLinearization.Preparation.AnalyticPlaneFactorial
public import UedaTypeLinearization.Background.CoherentIdealLocalGeneration

/-! Transport proved analytic factoriality to actual surface stalks and
derive local reduced-curve equations without general regular-local factoriality. -/
@[expose] public section
open Set Filter
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
open Extension
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

theorem surfacePoint_uniqueFactorization (hA : Background.PlaneHolomorphicAnalytic) (p : X) :
    UniqueFactorizationMonoid (HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({p} : Set X)) :=
  (analyticPlaneSurfaceEquiv hA p).toMulEquiv.uniqueFactorizationMonoid
    (AnalyticPlaneGerm.analyticPlane_uniqueFactorization hA)

theorem Background.reducedCurveLocalEquations_of_analytic_factorial_oka
    (hA : Background.PlaneHolomorphicAnalytic)
    (hOka : Background.OkaSecondIdealFiniteGeneration X) : Background.ReducedCurveLocalEquations X := by
  intro C hC p
  obtain ⟨V, hV, hp, n, f, hf, hfg⟩ := hOka C hC.isClosed hC.locally_analytic p p.property
  apply definingEquationAt_of_finite_generators C hC.isClosed p V hV hp n f hf hfg
  let R := HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X)
  let e := analyticPlaneSurfaceEquiv hA (p : X)
  letI : NoZeroDivisors R := by
    refine { eq_zero_or_eq_zero_of_mul_eq_zero := ?_ }
    intro a b hab
    have h : e.symm a * e.symm b = 0 := by rw [← map_mul, hab, map_zero]
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (e.symm.injective (by simpa only [map_zero] using h))
    · exact Or.inr (e.symm.injective (by simpa only [map_zero] using h))
  letI : IsDomain R := NoZeroDivisors.to_isDomain R
  letI : IsRegularLocalRing R :=
    surfacePoint_regularLocal (Background.planeWeierstrassPreparation_proved hA) hA (p : X)
  letI : UniqueFactorizationMonoid R := surfacePoint_uniqueFactorization hA (p : X)
  exact radical_curve_ideal_isPrincipal
    (Background.surfacePointKrullDimensionTwo_proved
      (Background.planeWeierstrassPreparation_proved hA) hA (p : X))
    (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (p : X)) (centerStalkIdeal_isRadical C (p : X))
    (hC.dimension_one (p : X) p.property)

end
end Ueda
