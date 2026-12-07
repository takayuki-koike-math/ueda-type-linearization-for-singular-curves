module
public import UedaTypeLinearization.Analyticity.PlaneAnalyticity
public import UedaTypeLinearization.Preparation.ReducedAnalyticFoundations

/-! Preparation, Noetherianity and factoriality for the actual analytic
germ rings, now without an external analyticity premise. -/
@[expose] public section
open scoped Manifold ContDiff
namespace Ueda.Background

theorem planeWeierstrassPreparation_unconditional : PlaneWeierstrassPreparation :=
  planeWeierstrassPreparation_proved planeHolomorphicAnalytic_proved

theorem analyticPlane_uniqueFactorization_unconditional :
    UniqueFactorizationMonoid Ueda.Extension.AnalyticPlaneGerm :=
  Ueda.Extension.AnalyticPlaneGerm.analyticPlane_uniqueFactorization planeHolomorphicAnalytic_proved

variable (X : Type) [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

theorem surfacePoint_uniqueFactorization_unconditional (p : X) :
    UniqueFactorizationMonoid ↥(HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({p} : Set X)) :=
  Ueda.surfacePoint_uniqueFactorization planeHolomorphicAnalytic_proved p

theorem surfacePointNoetherian_unconditional : SurfacePointNoetherian X :=
  surfacePointNoetherian_proved planeWeierstrassPreparation_unconditional planeHolomorphicAnalytic_proved

theorem surfacePointKrullDimensionTwo_unconditional : SurfacePointKrullDimensionTwo X :=
  surfacePointKrullDimensionTwo_proved planeWeierstrassPreparation_unconditional
    planeHolomorphicAnalytic_proved

end Ueda.Background
