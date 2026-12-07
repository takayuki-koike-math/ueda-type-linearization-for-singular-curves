module

public import UedaTypeLinearization.OrdinaryGluing.DescentSheaf


/-! Explicit local bases for a unit-cocycle descent sheaf. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.OrdinaryGluing.Descent
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option synthInstance.maxHeartbeats 200000
set_option Elab.async false
set_option maxHeartbeats 600000

variable {X R : Type}
  [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  (C : Set X) (W : R → Opens C)
  (t : ∀ r s, (SectionRing C (W r ⊓ W s))ˣ)

def CocycleLaw : Prop :=
  ∀ r s k (p : C) (hr : p ∈ W r) (hs : p ∈ W s) (hk : p ∈ W k),
    unitAt (t r s) ⟨p, hr, hs⟩ *
      unitAt (t s k) ⟨p, hs, hk⟩ =
        unitAt (t r k) ⟨p, hr, hk⟩

variable (ht : CocycleLaw C W t)

def localUnits (r s : R) : (SectionRing C (onOpen C W (W r) s))ˣ :=
  (t r s)⁻¹

include ht in
theorem localUnits_equation (r : R) :
    UnitDescentEquation C (onOpen C W (W r))
      (transitionOn C W t (W r)) (localUnits C W t r) := by
  intro s k p hs hk
  exact Formal.Descent.inverse_triangle _ _ _ _ _ (ht r s k p hs.1 hs.2 hk.2)
    (point_inv_val C (t r s) ⟨p, hs.1, hs.2⟩)
    (point_val_inv C (t r k) ⟨p, hs.1, hk.2⟩)

def localEquiv (r : R) :
    SectionRing C (W r) ≃ₗ[SectionRing C (W r)] Sections C W t (W r) :=
  globalDescentEquiv C (W r) (onOpen C W (W r)) (fun _ => inf_le_left)
    (transitionOn C W t (W r)) (localUnits C W t r) (localUnits_equation C W t ht r)
    (fun p => ⟨r, p.property, p.property⟩)

def localFrame (r : R) : Sections C W t (W r) := localEquiv C W t ht r 1

theorem localFrame_coefficient (r s : R) : (localFrame C W t ht r).val s = (t r s).val := by
  change (t r s).val * sectionRingRestriction C
    (homOfLE (show W r ⊓ W s ≤ W r from inf_le_left)) 1 = (t r s).val
  rw [map_one, mul_one]

theorem localFrame_overlap (r s : R) :
    restrict C W t (homOfLE (show W r ⊓ W s ≤ W r from inf_le_left)) (localFrame C W t ht r) =
      (t r s).val •
        restrict C W t (homOfLE (show W r ⊓ W s ≤ W s from inf_le_right)) (localFrame C W t ht s) := by
  apply Subtype.ext
  funext k
  apply Subtype.ext
  funext p
  change ((localFrame C W t ht r).val k).val ⟨p.val, p.property.1.1, p.property.2⟩ =
    unitAt (t r s) ⟨p.val, p.property.1⟩ *
      ((localFrame C W t ht s).val k).val ⟨p.val, p.property.1.2, p.property.2⟩
  rw [localFrame_coefficient, localFrame_coefficient]
  exact (ht r s k p.val p.property.1.1 p.property.1.2 p.property.2).symm

end
end Ueda.OrdinaryGluing.Descent
