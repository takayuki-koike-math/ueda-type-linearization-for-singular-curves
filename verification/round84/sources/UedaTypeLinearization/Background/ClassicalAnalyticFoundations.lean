module
public import UedaTypeLinearization.Background.ClassicalLocalFoundations
public import UedaTypeLinearization.Background.ReducedWeierstrassDerived

/-! Five independent local inputs. Generic simple fibres (C03), the singular
locus (C08), the reduced generator and its regular derivative are proved. -/
@[expose] public section
namespace Ueda.Geometry
open scoped Manifold ContDiff

structure ClassicalAnalyticFoundations (X : Type) [TopologicalSpace X]
    [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] : Prop where
  stein : Background.PolydiscSteinExtension
  preparation : Background.PlaneWeierstrassPreparation
  analytic : Background.PlaneHolomorphicAnalytic
  cartier : Background.ReducedCurveLocalEquations X
  pointDimension : Background.SurfacePointKrullDimensionTwo X

variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

def ClassicalAnalyticFoundations.toClassicalLocalFoundations (B : ClassicalAnalyticFoundations X) :
    ClassicalLocalFoundations X where
  stein := B.stein
  preparation := B.preparation
  simpleFibres := Background.reducedWeierstrassSimpleFibres_proved
  analytic := B.analytic
  cartier := B.cartier
  pointDimension := B.pointDimension

theorem ClassicalAnalyticFoundations.reduced (B : ClassicalAnalyticFoundations X) :
    Background.ReducedCurveGeneratorsReduced X := B.toClassicalLocalFoundations.reduced

theorem ClassicalAnalyticFoundations.jacobian (B : ClassicalAnalyticFoundations X) :
    Background.RegularCurveGeneratorDerivative X := B.toClassicalLocalFoundations.jacobian

theorem ClassicalAnalyticFoundations.singularLocus (B : ClassicalAnalyticFoundations X) :
    Background.ReducedCurveSingularLocus X := B.toClassicalLocalFoundations.singularLocus

end Ueda.Geometry
