module
public import UedaTypeLinearization.Preparation.SurfaceFactorial
public import UedaTypeLinearization.Background.CartanOkaFoundations

/-! Only C04, Oka II and Cartan B remain in the local analytic profile.
Preparation and factoriality are derived, not fields of this structure. -/
@[expose] public section
namespace Ueda.Geometry
open scoped Manifold ContDiff

structure ReducedAnalyticFoundations (X : Type) [TopologicalSpace X]
    [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] : Prop where
  cartanB : Background.CartanTheoremB
  okaSecond : Background.OkaSecondCoherence
  analytic : Background.PlaneHolomorphicAnalytic

variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem ReducedAnalyticFoundations.preparation (B : ReducedAnalyticFoundations X) :
    Background.PlaneWeierstrassPreparation := Background.planeWeierstrassPreparation_proved B.analytic

theorem ReducedAnalyticFoundations.stein (B : ReducedAnalyticFoundations X) :
    Background.PolydiscSteinExtension :=
  Background.polydiscSteinExtension_of_cartanB B.cartanB B.okaSecond B.analytic

theorem ReducedAnalyticFoundations.cartier (B : ReducedAnalyticFoundations X) :
    Background.ReducedCurveLocalEquations X :=
  Background.reducedCurveLocalEquations_of_analytic_factorial_oka B.analytic
    (Background.okaSecondIdealFiniteGeneration_of_coherence B.okaSecond)

def ReducedAnalyticFoundations.toClassicalAnalyticFoundations (B : ReducedAnalyticFoundations X) :
    ClassicalAnalyticFoundations X where
  stein := B.stein
  preparation := B.preparation
  analytic := B.analytic
  cartier := B.cartier
  pointDimension := Background.surfacePointKrullDimensionTwo_proved B.preparation B.analytic

theorem ReducedAnalyticFoundations.reduced (B : ReducedAnalyticFoundations X) :
    Background.ReducedCurveGeneratorsReduced X := B.toClassicalAnalyticFoundations.reduced

end Ueda.Geometry
