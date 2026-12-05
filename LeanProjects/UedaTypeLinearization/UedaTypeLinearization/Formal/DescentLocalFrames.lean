module

public import UedaTypeLinearization.FormalSheafAssembly

/-! Explicit local bases for a unit-cocycle descent sheaf. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Formal.Descent
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem inverse_triangle {A : Type*} [CommRing A] (x y z xi zi : A)
    (hxy : x * y = z) (hxi : xi * x = 1) (hzi : z * zi = 1) : xi = y * zi := by
  calc
    xi = xi * (z * zi) := by rw [hzi, mul_one]
    _ = ((xi * x) * y) * zi := by rw [← hxy]; ring
    _ = y * zi := by rw [hxi, one_mul]

variable {E X R : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  (C : Set X) (W : R → Opens C)
  (t : ∀ r s, (SectionRing (E := E) C (W r ⊓ W s))ˣ)

def CocycleLaw : Prop :=
  ∀ r s k (p : C) (hr : p ∈ W r) (hs : p ∈ W s) (hk : p ∈ W k) n,
    unitJetAt (E := E) (t r s) n ⟨p, hr, hs⟩ *
      unitJetAt (E := E) (t s k) n ⟨p, hs, hk⟩ =
        unitJetAt (E := E) (t r k) n ⟨p, hr, hk⟩

variable (ht : CocycleLaw C W t)

def localUnits (r s : R) : (SectionRing (E := E) C (onOpen C W (W r) s))ˣ :=
  (t r s)⁻¹

include ht in
theorem localUnits_equation (r : R) :
    UnitDescentEquation (E := E) C (onOpen C W (W r))
      (transitionOn C W t (W r)) (localUnits C W t r) := by
  intro s k p hs hk n
  exact inverse_triangle _ _ _ _ _ (ht r s k p hs.1 hs.2 hk.2 n)
    (jet_inv_val (E := E) C (t r s) n ⟨p, hs.1, hs.2⟩)
    (jet_val_inv (E := E) C (t r k) n ⟨p, hs.1, hk.2⟩)

def localEquiv (r : R) :
    SectionRing (E := E) C (W r) ≃ₗ[SectionRing (E := E) C (W r)] Sections C W t (W r) :=
  globalDescentEquiv (E := E) C (W r) (onOpen C W (W r)) (fun _ => inf_le_left)
    (transitionOn C W t (W r)) (localUnits C W t r) (localUnits_equation C W t ht r)
    (fun p => ⟨r, p.property, p.property⟩)

def localFrame (r : R) : Sections C W t (W r) := localEquiv C W t ht r 1

theorem localFrame_coefficient (r s : R) : (localFrame C W t ht r).val s = (t r s).val := by
  change (t r s).val * sectionRingRestriction (E := E) C
    (homOfLE (show W r ⊓ W s ≤ W r from inf_le_left)) 1 = (t r s).val
  rw [map_one, mul_one]

theorem localFrame_overlap (r s : R) :
    restrict C W t (homOfLE (show W r ⊓ W s ≤ W r from inf_le_left)) (localFrame C W t ht r) =
      (t r s).val •
        restrict C W t (homOfLE (show W r ⊓ W s ≤ W s from inf_le_right)) (localFrame C W t ht s) := by
  apply Subtype.ext
  funext k
  apply Subtype.ext
  funext n
  apply Subtype.ext
  funext p
  change (((localFrame C W t ht r).val k).val n).val ⟨p.val, p.property.1.1, p.property.2⟩ =
    unitJetAt (E := E) (t r s) n ⟨p.val, p.property.1⟩ *
      (((localFrame C W t ht s).val k).val n).val ⟨p.val, p.property.1.2, p.property.2⟩
  rw [localFrame_coefficient, localFrame_coefficient]
  exact (ht r s k p.val p.property.1.1 p.property.1.2 p.property.2 n).symm

end
end Ueda.Formal.Descent
