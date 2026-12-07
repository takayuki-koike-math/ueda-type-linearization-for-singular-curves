module
public import UedaTypeLinearization.GeometricPreparedEntry
public import UedaTypeLinearization.Background.RegularGeneratorDerivative
public import UedaTypeLinearization.Background.ReducedGeneratorFromDimension

/-! A seven-field entry interface. C09 is proved from C04; C07 is proved
from the standard dimension-two ambient point-ring fact. No UFD,
coherence, quantitative estimate, or extra curve-specific input is added. -/

@[expose] public section
namespace Ueda.Geometry
open scoped Manifold ContDiff

structure ClassicalCoverFoundations (X : Type) [TopologicalSpace X]
    [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] : Prop where
  stein : Background.PolydiscSteinExtension
  preparation : Background.PlaneWeierstrassPreparation
  simpleFibres : Background.ReducedWeierstrassSimpleFibres
  analytic : Background.PlaneHolomorphicAnalytic
  cartier : Background.ReducedCurveLocalEquations X
  pointDimension : Background.SurfacePointKrullDimensionTwo X
  singularLocus : Background.ReducedCurveSingularLocus X

variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

theorem ClassicalCoverFoundations.reduced (B : ClassicalCoverFoundations X) :
    Background.ReducedCurveGeneratorsReduced X :=
  Background.reducedCurveGeneratorsReduced_of_dimension B.pointDimension

theorem ClassicalCoverFoundations.jacobian (B : ClassicalCoverFoundations X) :
    Background.RegularCurveGeneratorDerivative X :=
  Background.regularCurveGeneratorDerivative_of_analytic B.analytic

def ClassicalCoverFoundations.toClassicalCoverFacts (B : ClassicalCoverFoundations X) :
    ClassicalCoverFacts X where
  stein := B.stein
  preparation := B.preparation
  simpleFibres := B.simpleFibres
  analytic := B.analytic
  cartier := B.cartier
  reduced := B.reduced
  singularLocus := B.singularLocus
  jacobian := B.jacobian

end Ueda.Geometry
