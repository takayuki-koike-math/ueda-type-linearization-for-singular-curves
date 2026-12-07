module
public import UedaTypeLinearization.Background.ClassicalAnalyticFoundations
public import UedaTypeLinearization.Background.CoherentIdealLocalGeneration

/-! Two explicit profiles. Dimension foundations discharge D01 without adding
an input. Named foundations also derive C06, using regular local factoriality
and the stated finite-generation consequence of Oka II. -/
@[expose] public section
namespace Ueda.Geometry
open scoped Manifold ContDiff

structure DimensionFoundations (X : Type) [TopologicalSpace X]
    [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] : Prop where
  stein : Background.PolydiscSteinExtension
  preparation : Background.PlaneWeierstrassPreparation
  analytic : Background.PlaneHolomorphicAnalytic
  cartier : Background.ReducedCurveLocalEquations X

structure NamedAnalyticFoundations (X : Type) [TopologicalSpace X]
    [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] : Prop where
  stein : Background.PolydiscSteinExtension
  preparation : Background.PlaneWeierstrassPreparation
  analytic : Background.PlaneHolomorphicAnalytic
  regularFactorial : Background.RegularLocalFactoriality
  okaSecond : Background.OkaSecondIdealFiniteGeneration X

variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

def DimensionFoundations.toClassicalAnalyticFoundations (B : DimensionFoundations X) :
    ClassicalAnalyticFoundations X where
  stein := B.stein
  preparation := B.preparation
  analytic := B.analytic
  cartier := B.cartier
  pointDimension := Background.surfacePointKrullDimensionTwo_proved B.preparation B.analytic

theorem DimensionFoundations.reduced (B : DimensionFoundations X) :
    Background.ReducedCurveGeneratorsReduced X := B.toClassicalAnalyticFoundations.reduced

theorem NamedAnalyticFoundations.cartier (B : NamedAnalyticFoundations X) :
    Background.ReducedCurveLocalEquations X :=
  Background.reducedCurveLocalEquations_of_regular_factorial_oka
    B.preparation B.analytic B.regularFactorial B.okaSecond

def NamedAnalyticFoundations.toClassicalAnalyticFoundations (B : NamedAnalyticFoundations X) :
    ClassicalAnalyticFoundations X where
  stein := B.stein
  preparation := B.preparation
  analytic := B.analytic
  cartier := B.cartier
  pointDimension := Background.surfacePointKrullDimensionTwo_proved B.preparation B.analytic

theorem NamedAnalyticFoundations.reduced (B : NamedAnalyticFoundations X) :
    Background.ReducedCurveGeneratorsReduced X := B.toClassicalAnalyticFoundations.reduced

end Ueda.Geometry
