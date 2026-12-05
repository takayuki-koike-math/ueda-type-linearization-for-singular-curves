module

public import UedaTypeLinearization.Ordinary.FlatNeighborhoodModels

/-! BG-019: injectivity of degree-one locally constant cohomology in the
direct limit over neighborhoods of a compact subset. This is the finite
cochain lifting/shrinking theorem, ANNS II.3.115 (i),(ii), II.3.117; also
Koike, arXiv:2409.20367v2, Lemma 2.1 (classical sheaf continuity).

Only LC cochains on actual open sets occur. No normal bundle, formal
completion, infinite type, small divisor or analytic estimate is assumed. -/

@[expose] public section
open Set
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flat
variable {X J : Type} [TopologicalSpace X]

structure TrivialNear (C : Set X) (V : J → Set X) (t : Cocycle V) (R : Type) where
  domain : R → Set X
  isOpen : ∀ r, IsOpen (domain r)
  source : R → J
  subordinate : ∀ r, domain r ⊆ V (source r)
  covers : C ⊆ ⋃ r, domain r
  gauge : Cochain domain
  equation : coboundary domain gauge =
    (show Refinement V domain from ⟨id, continuous_id, source, fun r _ hp => subordinate r hp⟩).pull _ _ t

end Flat
namespace Background

/-- Explicit classical premise BG-019. Compact sheaf continuity extends
a trivializing center 0-cochain after refinement; the discrepancy vanishes
after shrinking. The input cocycle need not be associated with a curve. -/
def CompactUnitaryCochainContinuity (X : Type) [TopologicalSpace X]
    [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] : Prop :=
  ∀ (C : Set X), IsCompact C → ∀ (J : Type) (V : J → Set X),
    (∀ j, IsOpen (V j)) → (C ⊆ ⋃ j, V j) → ∀ t : Flat.Cocycle V,
      Flat.classOf _ (t.onCenter V C) = 1 →
        ∃ (R : Type) (_ : Fintype R), Nonempty (Flat.TrivialNear C V t R)

end Background
end
end Ueda
