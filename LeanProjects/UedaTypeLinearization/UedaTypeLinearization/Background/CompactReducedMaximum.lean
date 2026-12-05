module

public import UedaTypeLinearization.Background.ReducedCurveGeometry

/-! One explicit classical Prop premise. ANNS III.2.90--91 (printed
p.451, PDF p.469) and the constant-modulus argument in III.2.130
(printed p.478, PDF p.496). Equal local moduli glue to a global
continuous plurisubharmonic function on a compact reduced complex
space. It is constant on each connected component, hence each local
holomorphic function is locally constant. No nonvanishing, connected
overlaps, coefficient sheaf, Cech bound, or main theorem is postulated.
The source-to-statement derivation is recorded in round25/BACKGROUND_REGISTER.md. -/

@[expose] public section
open Set
open scoped Topology Manifold ContDiff
namespace Ueda.Background

def CompactReducedNormRigidity (X : Type) [TopologicalSpace X]
    [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] : Prop :=
  ∀ (C : Set X), Geometry.ReducedAnalyticCurve C → IsCompact C →
    ∀ (J : Type) (V : J → Set X), (∀ j, IsOpen (V j)) → C ⊆ ⋃ j, V j →
    ∀ f : J → X → ℂ,
      (∀ j, LocallyHolomorphicOnSubset 𝓘(ℂ, ℂ × ℂ) (C ∩ V j) (f j)) →
      (∀ j k x, x ∈ C ∩ V j → x ∈ C ∩ V k → ‖f j x‖ = ‖f k x‖) →
      ∀ j, IsLocallyConstant (fun x : ↥(C ∩ V j) => f j x)

end Ueda.Background

