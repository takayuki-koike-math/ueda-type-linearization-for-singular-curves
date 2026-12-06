module
public import UedaTypeLinearization.Background.CartanBAnalyticExtension
public import UedaTypeLinearization.Background.OkaCoherenceBridge
public import UedaTypeLinearization.Background.NamedAnalyticFoundations

/-! Standard-name analytic inputs. Cartan B is positive-degree
cohomology vanishing for all coherent module sheaves on Stein domains
in C². Oka II is coherence of the actual full analytic ideal sheaf.
The former specialized extension and finite-generation inputs are
proved consequences, not additional fields of this record. -/
@[expose] public section
namespace Ueda.Geometry
open scoped Manifold ContDiff

structure CartanOkaFoundations (X : Type) [TopologicalSpace X]
    [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] : Prop where
  cartanB : Background.CartanTheoremB
  okaSecond : Background.OkaSecondCoherence
  preparation : Background.PlaneWeierstrassPreparation
  analytic : Background.PlaneHolomorphicAnalytic
  regularFactorial : Background.RegularLocalFactoriality

variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem CartanOkaFoundations.stein (B : CartanOkaFoundations X) :
    Background.PolydiscSteinExtension :=
  Background.polydiscSteinExtension_of_cartanB B.cartanB B.okaSecond B.analytic

def CartanOkaFoundations.toNamedAnalyticFoundations (B : CartanOkaFoundations X) :
    NamedAnalyticFoundations X where
  stein := B.stein
  preparation := B.preparation
  analytic := B.analytic
  regularFactorial := B.regularFactorial
  okaSecond := Background.okaSecondIdealFiniteGeneration_of_coherence B.okaSecond

theorem CartanOkaFoundations.cartier (B : CartanOkaFoundations X) :
    Background.ReducedCurveLocalEquations X := B.toNamedAnalyticFoundations.cartier

theorem CartanOkaFoundations.reduced (B : CartanOkaFoundations X) :
    Background.ReducedCurveGeneratorsReduced X := B.toNamedAnalyticFoundations.reduced

end Ueda.Geometry
