module
public import UedaTypeLinearization.Analyticity.CartanOkaCore
public import UedaTypeLinearization.Oka.CurveLocalEquations
public import UedaTypeLinearization.Oka.PlaneMatrixRelations

/-! Round81 analytic profile. The curve Cartier statement and Oka I in
uniform local-relation form are proved independently of Oka II. Oka II
is retained only for the categorical ideal-coherence input to Cartan B;
the uncompleted categorical bridge is not silently assumed. -/
@[expose] public section
namespace Ueda.Geometry
open scoped Manifold ContDiff

structure SurfaceOkaCore (X : Type) [TopologicalSpace X]
    [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] : Prop where
  cartanB : Background.CartanTheoremB
  okaSecond : Background.OkaSecondCoherence

variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem SurfaceOkaCore.analytic (_B : SurfaceOkaCore X) : Background.PlaneHolomorphicAnalytic :=
  Background.planeHolomorphicAnalytic_proved

theorem SurfaceOkaCore.cartier (_B : SurfaceOkaCore X) : Background.ReducedCurveLocalEquations X :=
  Background.reducedCurveLocalEquations_unconditional

theorem SurfaceOkaCore.reduced (_B : SurfaceOkaCore X) : Background.ReducedCurveGeneratorsReduced X :=
  Background.reducedCurveGeneratorsReduced_of_dimension
    (Background.surfacePointKrullDimensionTwo_unconditional X)

def SurfaceOkaCore.toClassicalAnalyticFoundations (B : SurfaceOkaCore X) :
    ClassicalAnalyticFoundations X where
  stein := Background.polydiscSteinExtension_of_cartanB B.cartanB B.okaSecond B.analytic
  preparation := Background.planeWeierstrassPreparation_unconditional
  analytic := B.analytic
  cartier := B.cartier
  pointDimension := Background.surfacePointKrullDimensionTwo_unconditional X

end Ueda.Geometry
