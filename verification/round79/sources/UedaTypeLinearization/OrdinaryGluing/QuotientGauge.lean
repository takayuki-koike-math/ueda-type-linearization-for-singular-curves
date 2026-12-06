module

public import UedaTypeLinearization.OrdinaryGluing.GaugeInverse


/-! The Cartier and flat normal sheaves themselves, with their actual ordinary transitions. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.OrdinaryGluing
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option synthInstance.maxHeartbeats 200000
set_option Elab.async false
set_option maxHeartbeats 700000

namespace Descent
variable {X R : Type}
  [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  (C : Set X) (W : R → Opens C)
  (a b : ∀ r s, (SectionRing C (W r ⊓ W s))ˣ)
  (u : ∀ r, (SectionRing C (W r))ˣ)

theorem quotientEquation_iff_gauge :
    UnitDescentEquation C W (fun r s => a r s * (b r s)⁻¹) u ↔ GaugeEquation C W a b u := by
  constructor
  · intro h r s p hr hs
    exact (Formal.quotient_equation_scalar _ _ _ _ _
      (point_val_inv C (b r s) ⟨p, hr, hs⟩)).mp (h r s p hr hs)
  · intro h r s p hr hs
    exact (Formal.quotient_equation_scalar _ _ _ _ _
      (point_val_inv C (b r s) ⟨p, hr, hs⟩)).mpr (h r s p hr hs)

end Descent

end
end Ueda.OrdinaryGluing
