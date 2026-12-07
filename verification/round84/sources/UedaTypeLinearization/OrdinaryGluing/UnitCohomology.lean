module

public import UedaTypeLinearization.OrdinaryGluing.QuotientGauge
public import Mathlib.GroupTheory.QuotientGroup.Defs


/-! Actual ordinary unit cocycles, coboundaries, and their abelian quotient group. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.OrdinaryGluing.Cech
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option synthInstance.maxHeartbeats 200000
set_option Elab.async false
set_option maxHeartbeats 800000
variable {X R : Type}
  [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  (C : Set X) (W : R → Opens C)

def jetRingHom (U : Opens C)  (p : U) :
    SectionRing C U →+* PointRing C  p.val where
  toFun s := s.val p
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def pointUnit {U : Opens C} (u : (SectionRing C U)ˣ)  (p : U) :
    (PointRing C  p.val)ˣ := Units.map (jetRingHom C U  p).toMonoidHom u

def cocycles : Subgroup (∀ r s, (SectionRing C (W r ⊓ W s))ˣ) where
  carrier := {t | Descent.CocycleLaw C W t}
  one_mem' := by intro r s k p hr hs hk ; exact one_mul 1
  mul_mem' := by
    intro a b ha hb r s k p hr hs hk
    change (unitAt (a r s) ⟨p, hr, hs⟩ * unitAt (b r s) ⟨p, hr, hs⟩) *
      (unitAt (a s k) ⟨p, hs, hk⟩ * unitAt (b s k) ⟨p, hs, hk⟩) =
      unitAt (a r k) ⟨p, hr, hk⟩ * unitAt (b r k) ⟨p, hr, hk⟩
    rw [mul_mul_mul_comm, ha r s k p hr hs hk, hb r s k p hr hs hk]
  inv_mem' := by
    intro a ha r s k p hr hs hk
    have h : pointUnit C (a r s) ⟨p, hr, hs⟩ * pointUnit C (a s k) ⟨p, hs, hk⟩ =
        pointUnit C (a r k) ⟨p, hr, hk⟩ := Units.ext (ha r s k p hr hs hk)
    exact Formal.units_inverse_cocycle_map (RingHom.id _) _ _ _ h

abbrev Cocycle := ↥(cocycles C W)

def boundaryValues (u : ∀ r, (SectionRing C (W r))ˣ) (r s : R) :
    (SectionRing C (W r ⊓ W s))ˣ :=
  Units.map (sectionRingRestriction C
    (homOfLE (show W r ⊓ W s ≤ W r from inf_le_left))).toMonoidHom (u r) *
  (Units.map (sectionRingRestriction C
    (homOfLE (show W r ⊓ W s ≤ W s from inf_le_right))).toMonoidHom (u s))⁻¹

theorem boundaryValues_cocycle (u : ∀ r, (SectionRing C (W r))ˣ) :
    Descent.CocycleLaw C W (boundaryValues C W u) := by
  intro r s k p hr hs hk
  have h : (pointUnit C (u r) ⟨p, hr⟩ * (pointUnit C (u s) ⟨p, hs⟩)⁻¹) *
      (pointUnit C (u s) ⟨p, hs⟩ * (pointUnit C (u k) ⟨p, hk⟩)⁻¹) =
      pointUnit C (u r) ⟨p, hr⟩ * (pointUnit C (u k) ⟨p, hk⟩)⁻¹ := by
    simp only [mul_assoc, inv_mul_cancel_left]
  exact congrArg Units.val h

def boundary : (∀ r, (SectionRing C (W r))ˣ) →* Cocycle C W where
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

def coboundaries : Subgroup (Cocycle C W) := (boundary C W).range

def Class : Type := Cocycle C W ⧸ coboundaries C W

instance classCommGroup : CommGroup (Class C W) :=
  inferInstanceAs (CommGroup (Cocycle C W ⧸ coboundaries C W))

def classOf : Cocycle C W →* Class C W :=
  QuotientGroup.mk' (coboundaries C W)

theorem boundary_equation (u : ∀ r, (SectionRing C (W r))ˣ) :
    UnitDescentEquation C W (boundaryValues C W u) u := by
  intro r s p hr hs
  have h : pointUnit C (u r) ⟨p, hr⟩ =
      (pointUnit C (u r) ⟨p, hr⟩ * (pointUnit C (u s) ⟨p, hs⟩)⁻¹) *
        pointUnit C (u s) ⟨p, hs⟩ := by simp only [mul_assoc, inv_mul_cancel, mul_one]
  exact congrArg Units.val h

theorem boundary_eq_of_equation (a : Cocycle C W)
    (u : ∀ r, (SectionRing C (W r))ˣ) (hu : UnitDescentEquation C W a.val u) :
    boundary C W u = a := by
  apply Subtype.ext
  funext r s
  apply Units.ext
  apply Subtype.ext
  funext p
  have he : pointUnit C (u r) ⟨p.val, p.property.1⟩ =
      pointUnit C (a.val r s)  p * pointUnit C (u s) ⟨p.val, p.property.2⟩ :=
    Units.ext (hu r s p.val p.property.1 p.property.2)
  have hh : pointUnit C (u r) ⟨p.val, p.property.1⟩ *
      (pointUnit C (u s) ⟨p.val, p.property.2⟩)⁻¹ = pointUnit C (a.val r s)  p := by
    rw [he, mul_assoc, mul_inv_cancel, mul_one]
  exact congrArg Units.val hh

theorem mem_coboundaries_iff (a : Cocycle C W) :
    a ∈ coboundaries C W ↔ ∃ u, UnitDescentEquation C W a.val u := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, boundary_equation C W u⟩
  · rintro ⟨u, hu⟩
    exact ⟨u, boundary_eq_of_equation C W a u hu⟩

theorem class_eq_one_iff (a : Cocycle C W) :
    classOf C W a = 1 ↔ ∃ u, UnitDescentEquation C W a.val u :=
  (QuotientGroup.eq_one_iff a).trans (mem_coboundaries_iff C W a)

end
end Ueda.OrdinaryGluing.Cech
