module

public import UedaTypeLinearization.OrdinaryGluing.ScalarGluing


/-! Modules of twisted compatible local ordinary sections. Compatible
unit changes identify these modules with actual global ordinary sections,
using unique sheaf gluing rather than a supplied global section. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.OrdinaryGluing
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option synthInstance.maxHeartbeats 200000
set_option Elab.async false
set_option maxHeartbeats 400000
set_option Elab.async false

variable {X R : Type}
  [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  (C : Set X) (U : Opens C) (V : R → Opens C) (hsub : ∀ r, V r ≤ U)

def familyModule : Module (SectionRing C U) (∀ r, SectionRing C (V r)) :=
  Formal.restrictionFamilyModule (SectionRing C U)
    (fun r => SectionRing C (V r))
    (fun r => sectionRingRestriction C (homOfLE (hsub r)))

def TwistedFamily (t : ∀ r s, (SectionRing C (V r ⊓ V s))ˣ)
    (f : ∀ r, SectionRing C (V r)) : Prop :=
  ∀ r s (p : C) (hr : p ∈ V r) (hs : p ∈ V s),
    unitAt (t r s) ⟨p, hr, hs⟩ * (f r).val ⟨p, hr⟩ =
      (f s).val ⟨p, hs⟩

def descentSubmodule (t : ∀ r s, (SectionRing C (V r ⊓ V s))ˣ) :
    letI := familyModule C U V hsub
    Submodule (SectionRing C U) (∀ r, SectionRing C (V r)) := by
  letI := familyModule C U V hsub
  exact {
  carrier := {f | TwistedFamily C V t f}
  zero_mem' := by intro r s p hr hs ; exact mul_zero _
  add_mem' := by
    intro f g hf hg r s p hr hs
    change unitAt (t r s) ⟨p, hr, hs⟩ *
      ((f r).val ⟨p, hr⟩ + (g r).val ⟨p, hr⟩) =
      (f s).val ⟨p, hs⟩ + (g s).val ⟨p, hs⟩
    rw [mul_add, hf r s p hr hs, hg r s p hr hs]
  smul_mem' := by
    intro a f hf r s p hr hs
    change unitAt (t r s) ⟨p, hr, hs⟩ *
      ((a.val ⟨p, hsub r hr⟩) * (f r).val ⟨p, hr⟩) =
      (a.val ⟨p, hsub s hs⟩) * (f s).val ⟨p, hs⟩
    rw [← hf r s p hr hs]
    exact mul_left_comm _ _ _
  }

abbrev DescentSection (t : ∀ r s, (SectionRing C (V r ⊓ V s))ˣ) :=
  ↥(descentSubmodule C U V hsub t)

def UnitDescentEquation (t : ∀ r s, (SectionRing C (V r ⊓ V s))ˣ)
    (u : ∀ r, (SectionRing C (V r))ˣ) : Prop :=
  ∀ r s (p : C) (hr : p ∈ V r) (hs : p ∈ V s),
    unitAt (u r) ⟨p, hr⟩ =
      unitAt (t r s) ⟨p, hr, hs⟩ * unitAt (u s) ⟨p, hs⟩

theorem point_inv_val {W : Opens C} (u : (SectionRing C W)ˣ)  (p : W) :
    unitAt (u⁻¹)  p * unitAt u  p = 1 :=
  congrArg (fun a : SectionRing C W => a.val p) (Units.inv_mul u)

theorem point_val_inv {W : Opens C} (u : (SectionRing C W)ˣ)  (p : W) :
    unitAt u  p * unitAt (u⁻¹)  p = 1 :=
  congrArg (fun a : SectionRing C W => a.val p) (Units.mul_inv u)

variable (t : ∀ r s, (SectionRing C (V r ⊓ V s))ˣ)
  (u : ∀ r, (SectionRing C (V r))ˣ)
  (hu : UnitDescentEquation C V t u)

include hu in
theorem twisted_iff_normalized_matching (f : ∀ r, SectionRing C (V r)) :
    TwistedFamily C V t f ↔ MatchingSections C V (fun r => (u r).val * f r) := by
  constructor
  · intro hf r s p hr hs
    exact (Formal.weighted_equation_iff _ _ _ _ _ _
      (point_inv_val C (u s) ⟨p, hs⟩) (hu r s p hr hs)).mp (hf r s p hr hs)
  · intro hf r s p hr hs
    exact (Formal.weighted_equation_iff _ _ _ _ _ _
      (point_inv_val C (u s) ⟨p, hs⟩) (hu r s p hr hs)).mpr (hf r s p hr hs)

def globalToFamily :
    letI := familyModule C U V hsub
    SectionRing C U →ₗ[SectionRing C U]
    (∀ r, SectionRing C (V r)) :=
  Formal.restrictionFamilyLinear (SectionRing C U)
    (fun r => SectionRing C (V r))
    (fun r => sectionRingRestriction C (homOfLE (hsub r)))
    (fun r => (u r).inv)

include hu in
theorem globalToFamily_mem (a : SectionRing C U) :
    globalToFamily C U V hsub u a ∈ descentSubmodule C U V hsub t := by
  apply (twisted_iff_normalized_matching C V t u hu _).mpr
  intro r s p hr hs
  change unitAt (u r) ⟨p, hr⟩ *
    (unitAt ((u r)⁻¹) ⟨p, hr⟩ * a.val ⟨p, hsub r hr⟩) =
    unitAt (u s) ⟨p, hs⟩ *
    (unitAt ((u s)⁻¹) ⟨p, hs⟩ * a.val ⟨p, hsub s hs⟩)
  rw [← mul_assoc, point_val_inv, one_mul, ← mul_assoc, point_val_inv, one_mul]

def globalToDescent :
    letI := familyModule C U V hsub
    SectionRing C U →ₗ[SectionRing C U]
    DescentSection C U V hsub t := by
  letI := familyModule C U V hsub
  exact (globalToFamily C U V hsub u).codRestrict
    (descentSubmodule C U V hsub t)
    (globalToFamily_mem C U V hsub t u hu)

variable (hcover : ∀ p : U, ∃ r, p.val ∈ V r)

include hcover in
theorem globalToDescent_injective :
    Function.Injective (globalToDescent C U V hsub t u hu) := by
  intro a b he
  apply sectionRing_ext_of_cover C U V hsub hcover a b
  intro r
  have h := congrArg (fun f : DescentSection C U V hsub t => (u r).val * f.val r) he
  change (u r).val * ((u r).inv * _) = (u r).val * ((u r).inv * _) at h
  have hr : sectionRingRestriction C (homOfLE (hsub r)) a =
      sectionRingRestriction C (homOfLE (hsub r)) b := by
    simpa only [← mul_assoc, (u r).val_inv, one_mul] using h
  exact hr

include hcover in
theorem globalToDescent_surjective :
    Function.Surjective (globalToDescent C U V hsub t u hu) := by
  intro f
  have hf := (twisted_iff_normalized_matching C V t u hu f.val).mp f.property
  let a : SectionRing C U :=
    glueSectionRing C U V hsub hcover (fun r => (u r).val * f.val r) hf
  have ha (r : R) : sectionRingRestriction C (homOfLE (hsub r)) a =
      (u r).val * f.val r := by
    exact glueSectionRing_restrict C U V hsub hcover _ hf r
  refine ⟨a, ?_⟩
  apply Subtype.ext
  funext r
  change (u r).inv * sectionRingRestriction C (homOfLE (hsub r)) a = f.val r
  rw [ha r]
  rw [← mul_assoc, (u r).inv_val, one_mul]

def globalDescentEquiv :
    letI := familyModule C U V hsub
    SectionRing C U ≃ₗ[SectionRing C U]
    DescentSection C U V hsub t := by
  letI := familyModule C U V hsub
  exact LinearEquiv.ofBijective (globalToDescent C U V hsub t u hu)
   ⟨globalToDescent_injective C U V hsub t u hu hcover,
      globalToDescent_surjective C U V hsub t u hu hcover⟩

theorem globalDescentEquiv_local (a : SectionRing C U) (r : R) :
    (globalDescentEquiv C U V hsub t u hu hcover a).val r =
      (u r).inv * sectionRingRestriction C (homOfLE (hsub r)) a := rfl

end
end Ueda.OrdinaryGluing
