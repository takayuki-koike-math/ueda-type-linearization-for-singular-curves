module
public import UedaTypeLinearization.Analyticity.UnconditionalLocalAlgebra

/-! The remaining local analytic input consists precisely of Cartan B
and Oka's second coherence theorem. Analyticity is proved, not a field. -/
@[expose] public section
namespace Ueda.Geometry
open scoped Manifold ContDiff

structure CartanOkaCore (X : Type) [TopologicalSpace X]
    [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] : Prop where
  cartanB : Background.CartanTheoremB
  okaSecond : Background.OkaSecondCoherence

variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

def CartanOkaCore.toReducedAnalyticFoundations (B : CartanOkaCore X) :
    ReducedAnalyticFoundations X where
  cartanB := B.cartanB
  okaSecond := B.okaSecond
  analytic := Background.planeHolomorphicAnalytic_proved

theorem CartanOkaCore.analytic (_B : CartanOkaCore X) : Background.PlaneHolomorphicAnalytic :=
  Background.planeHolomorphicAnalytic_proved

theorem CartanOkaCore.cartier (B : CartanOkaCore X) : Background.ReducedCurveLocalEquations X :=
  B.toReducedAnalyticFoundations.cartier

theorem CartanOkaCore.reduced (B : CartanOkaCore X) : Background.ReducedCurveGeneratorsReduced X :=
  B.toReducedAnalyticFoundations.reduced

def CartanOkaCore.toClassicalAnalyticFoundations (B : CartanOkaCore X) :
    ClassicalAnalyticFoundations X := B.toReducedAnalyticFoundations.toClassicalAnalyticFoundations

end Ueda.Geometry
