module

public import UedaTypeLinearization.FormalCanonicalAssembly
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-! Actual formal unit cocycles, coboundaries, and their abelian quotient group. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Formal.Cech
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {E X R : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  (C : Set X) (W : R → Opens C)

def jetRingHom (U : Opens C) (n : ℕ) (p : U) :
    SectionRing (E := E) C U →+* PointRing (E := E) C n p.val where
  toFun s := (s.val n).val p
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def pointUnit {U : Opens C} (u : (SectionRing (E := E) C U)ˣ) (n : ℕ) (p : U) :
    (PointRing (E := E) C n p.val)ˣ := Units.map (jetRingHom (E := E) C U n p).toMonoidHom u

def cocycles : Subgroup (∀ r s, (SectionRing (E := E) C (W r ⊓ W s))ˣ) where
  carrier := {t | Descent.CocycleLaw C W t}
  one_mem' := by intro r s k p hr hs hk n; exact one_mul 1
  mul_mem' := by
    intro a b ha hb r s k p hr hs hk n
    change (unitJetAt (E := E) (a r s) n ⟨p, hr, hs⟩ * unitJetAt (E := E) (b r s) n ⟨p, hr, hs⟩) *
      (unitJetAt (E := E) (a s k) n ⟨p, hs, hk⟩ * unitJetAt (E := E) (b s k) n ⟨p, hs, hk⟩) =
      unitJetAt (E := E) (a r k) n ⟨p, hr, hk⟩ * unitJetAt (E := E) (b r k) n ⟨p, hr, hk⟩
    rw [mul_mul_mul_comm, ha r s k p hr hs hk n, hb r s k p hr hs hk n]
  inv_mem' := by
    intro a ha r s k p hr hs hk n
    have h : pointUnit C (a r s) n ⟨p, hr, hs⟩ * pointUnit C (a s k) n ⟨p, hs, hk⟩ =
        pointUnit C (a r k) n ⟨p, hr, hk⟩ := Units.ext (ha r s k p hr hs hk n)
    exact units_inverse_cocycle_map (RingHom.id _) _ _ _ h

abbrev Cocycle := ↥(cocycles (E := E) C W)

def boundaryValues (u : ∀ r, (SectionRing (E := E) C (W r))ˣ) (r s : R) :
    (SectionRing (E := E) C (W r ⊓ W s))ˣ :=
  Units.map (sectionRingRestriction (E := E) C
    (homOfLE (show W r ⊓ W s ≤ W r from inf_le_left))).toMonoidHom (u r) *
  (Units.map (sectionRingRestriction (E := E) C
    (homOfLE (show W r ⊓ W s ≤ W s from inf_le_right))).toMonoidHom (u s))⁻¹

theorem boundaryValues_cocycle (u : ∀ r, (SectionRing (E := E) C (W r))ˣ) :
    Descent.CocycleLaw C W (boundaryValues C W u) := by
  intro r s k p hr hs hk n
  have h : (pointUnit C (u r) n ⟨p, hr⟩ * (pointUnit C (u s) n ⟨p, hs⟩)⁻¹) *
      (pointUnit C (u s) n ⟨p, hs⟩ * (pointUnit C (u k) n ⟨p, hk⟩)⁻¹) =
      pointUnit C (u r) n ⟨p, hr⟩ * (pointUnit C (u k) n ⟨p, hk⟩)⁻¹ := by
    simp only [mul_assoc, inv_mul_cancel_left]
  exact congrArg Units.val h

def boundary : (∀ r, (SectionRing (E := E) C (W r))ˣ) →* Cocycle (E := E) C W where
  toFun u := ⟨boundaryValues C W u, boundaryValues_cocycle C W u⟩
  map_one' := by
    apply Subtype.ext
    funext r s
    change boundaryValues C W 1 r s = 1
    simp only [boundaryValues, Pi.one_apply, map_one, inv_one, mul_one]
  map_mul' u v := by
    apply Subtype.ext
    funext r s
    change boundaryValues C W (u * v) r s = boundaryValues C W u r s * boundaryValues C W v r s
    simp only [boundaryValues, Pi.mul_apply, map_mul, mul_inv]
    exact mul_mul_mul_comm _ _ _ _

def coboundaries : Subgroup (Cocycle (E := E) C W) := (boundary (E := E) C W).range

def Class : Type := Cocycle (E := E) C W ⧸ coboundaries (E := E) C W

instance classCommGroup : CommGroup (Class (E := E) C W) :=
  inferInstanceAs (CommGroup (Cocycle (E := E) C W ⧸ coboundaries (E := E) C W))

def classOf : Cocycle (E := E) C W →* Class (E := E) C W :=
  QuotientGroup.mk' (coboundaries (E := E) C W)

theorem boundary_equation (u : ∀ r, (SectionRing (E := E) C (W r))ˣ) :
    UnitDescentEquation C W (boundaryValues C W u) u := by
  intro r s p hr hs n
  have h : pointUnit C (u r) n ⟨p, hr⟩ =
      (pointUnit C (u r) n ⟨p, hr⟩ * (pointUnit C (u s) n ⟨p, hs⟩)⁻¹) *
        pointUnit C (u s) n ⟨p, hs⟩ := by simp only [mul_assoc, inv_mul_cancel, mul_one]
  exact congrArg Units.val h

theorem boundary_eq_of_equation (a : Cocycle (E := E) C W)
    (u : ∀ r, (SectionRing (E := E) C (W r))ˣ) (hu : UnitDescentEquation C W a.val u) :
    boundary C W u = a := by
  apply Subtype.ext
  funext r s
  apply Units.ext
  apply Subtype.ext
  funext n
  apply Subtype.ext
  funext p
  have he : pointUnit C (u r) n ⟨p.val, p.property.1⟩ =
      pointUnit C (a.val r s) n p * pointUnit C (u s) n ⟨p.val, p.property.2⟩ :=
    Units.ext (hu r s p.val p.property.1 p.property.2 n)
  have hh : pointUnit C (u r) n ⟨p.val, p.property.1⟩ *
      (pointUnit C (u s) n ⟨p.val, p.property.2⟩)⁻¹ = pointUnit C (a.val r s) n p := by
    rw [he, mul_assoc, mul_inv_cancel, mul_one]
  exact congrArg Units.val hh

theorem mem_coboundaries_iff (a : Cocycle (E := E) C W) :
    a ∈ coboundaries C W ↔ ∃ u, UnitDescentEquation C W a.val u := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, boundary_equation C W u⟩
  · rintro ⟨u, hu⟩
    exact ⟨u, boundary_eq_of_equation C W a u hu⟩

theorem class_eq_one_iff (a : Cocycle (E := E) C W) :
    classOf C W a = 1 ↔ ∃ u, UnitDescentEquation C W a.val u :=
  (QuotientGroup.eq_one_iff a).trans (mem_coboundaries_iff C W a)

end
end Ueda.Formal.Cech
