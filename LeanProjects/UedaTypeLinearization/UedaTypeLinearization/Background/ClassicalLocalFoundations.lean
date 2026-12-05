module
public import UedaTypeLinearization.Background.ClassicalCoverFoundations
public import UedaTypeLinearization.Background.SingularLocusFromPreparation

/-! Six primitive local inputs. The singular-locus field is computed from
the existing local preparation inputs instead of being requested again. -/
@[expose] public section
namespace Ueda.Geometry
open scoped Manifold ContDiff

structure ClassicalLocalFoundations (X : Type) [TopologicalSpace X]
    [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] : Prop where
  stein : Background.PolydiscSteinExtension
  preparation : Background.PlaneWeierstrassPreparation
  simpleFibres : Background.ReducedWeierstrassSimpleFibres
  analytic : Background.PlaneHolomorphicAnalytic
  cartier : Background.ReducedCurveLocalEquations X
  pointDimension : Background.SurfacePointKrullDimensionTwo X

variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

theorem ClassicalLocalFoundations.reduced (B : ClassicalLocalFoundations X) :
    Background.ReducedCurveGeneratorsReduced X :=
  Background.reducedCurveGeneratorsReduced_of_dimension B.pointDimension

theorem ClassicalLocalFoundations.jacobian (B : ClassicalLocalFoundations X) :
    Background.RegularCurveGeneratorDerivative X :=
  Background.regularCurveGeneratorDerivative_of_analytic B.analytic

theorem ClassicalLocalFoundations.singularLocus (B : ClassicalLocalFoundations X) :
    Background.ReducedCurveSingularLocus X :=
  Background.reducedCurveSingularLocus_of_preparation B.preparation B.simpleFibres
    B.analytic B.cartier B.pointDimension

def ClassicalLocalFoundations.toClassicalCoverFoundations (B : ClassicalLocalFoundations X) :
    ClassicalCoverFoundations X where
  stein := B.stein
  preparation := B.preparation
  simpleFibres := B.simpleFibres
  analytic := B.analytic
  cartier := B.cartier
  pointDimension := B.pointDimension
  singularLocus := B.singularLocus

end Ueda.Geometry
