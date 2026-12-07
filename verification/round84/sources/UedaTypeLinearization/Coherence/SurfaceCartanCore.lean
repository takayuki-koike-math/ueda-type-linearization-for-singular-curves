module
public import UedaTypeLinearization.Analyticity.CartanOkaCore
public import UedaTypeLinearization.Oka.CurveLocalEquations
public import UedaTypeLinearization.Coherence.CartanBWithoutOkaII

/-! Only Cartan B remains in the analytic core. Oka I for the actual structure
sheaf and coherence of the full hypersurface ideal are proved. -/
@[expose] public section
namespace Ueda.Geometry
open scoped Manifold ContDiff

structure SurfaceCartanCore (X : Type) [TopologicalSpace X]
    [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] : Prop where
  cartanB : Background.CartanTheoremB

variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem SurfaceCartanCore.analytic (_B : SurfaceCartanCore X) : Background.PlaneHolomorphicAnalytic :=
  Background.planeHolomorphicAnalytic_proved

theorem SurfaceCartanCore.cartier (_B : SurfaceCartanCore X) : Background.ReducedCurveLocalEquations X :=
  Background.reducedCurveLocalEquations_unconditional

theorem SurfaceCartanCore.reduced (_B : SurfaceCartanCore X) : Background.ReducedCurveGeneratorsReduced X :=
  Background.reducedCurveGeneratorsReduced_of_dimension
    (Background.surfacePointKrullDimensionTwo_unconditional X)

def SurfaceCartanCore.toClassicalAnalyticFoundations (B : SurfaceCartanCore X) :
    ClassicalAnalyticFoundations X where
  stein := Background.polydiscSteinExtension_of_cartanB_alone B.cartanB
  preparation := Background.planeWeierstrassPreparation_unconditional
  analytic := B.analytic
  cartier := B.cartier
  pointDimension := Background.surfacePointKrullDimensionTwo_unconditional X

end Ueda.Geometry
