module

public import UedaTypeLinearization.Formal.CompletionGluing

/-! Modules of twisted compatible local formal sections. Compatible
unit changes identify these modules with actual global formal sections,
using unique sheaf gluing rather than a supplied global section. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option Elab.async false

theorem weighted_equation_iff {A : Type*} [CommRing A] (a b bi t x y : A)
    (hb : bi * b = 1) (ha : a = t * b) :
    t * x = y ↔ a * x = b * y := by
  constructor
  · intro h
    calc
      a * x = b * (t * x) := by rw [ha]; ring
      _ = b * y := congrArg (b * ·) h
  · intro h
    calc
      t * x = (bi * b) * (t * x) := by rw [hb, one_mul]
      _ = bi * (a * x) := by rw [ha]; ring
      _ = bi * (b * y) := congrArg (bi * ·) h
      _ = y := by rw [← mul_assoc, hb, one_mul]

/-- A product of rings is an A-module via the given restriction maps. -/
def restrictionFamilyModule {K : Type*} (A : Type*) [CommRing A]
    (B : K → Type*) [∀ k, CommRing (B k)] (res : ∀ k, A →+* B k) :
    Module A (∀ k, B k) where
  smul a f k := res k a * f k
  one_smul f := by funext k; exact (congrArg (· * f k) (map_one (res k))).trans (one_mul _)
  mul_smul a b f := by funext k; change res k (a * b) * f k = res k a * (res k b * f k); rw [map_mul, mul_assoc]
  smul_zero a := by funext k; exact mul_zero _
  smul_add a f g := by funext k; exact mul_add _ _ _
  add_smul a b f := by funext k; change res k (a + b) * f k = res k a * f k + res k b * f k; rw [map_add, add_mul]
  zero_smul f := by funext k; exact (congrArg (· * f k) (map_zero (res k))).trans (zero_mul _)

/-- Multiplication by a fixed local coefficient after restricting a global scalar. -/
def restrictionFamilyLinear {K : Type*} (A : Type*) [CommRing A]
    (B : K → Type*) [∀ k, CommRing (B k)] (res : ∀ k, A →+* B k)
    (c : ∀ k, B k) :
    letI := restrictionFamilyModule A B res
    A →ₗ[A] (∀ k, B k) := by
  letI := restrictionFamilyModule A B res
  exact {
    toFun a k := c k * res k a
    map_add' a b := by funext k; exact (congrArg (c k * ·) (map_add (res k) a b)).trans (mul_add _ _ _)
    map_smul' a b := by
      funext k
      change c k * res k (a * b) = res k a * (c k * res k b)
      rw [map_mul, mul_left_comm] }

variable {E X R : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  (C : Set X) (U : Opens C) (V : R → Opens C) (hsub : ∀ r, V r ≤ U)

/-- The actual completion, with a fixed ring instance for module constructions. -/
def SectionRing (D : Set X) (W : Opens D) : Type := Completion (E := E) D W

instance sectionRingCommRing (D : Set X) (W : Opens D) : CommRing (SectionRing (E := E) D W) := by
  unfold SectionRing
  infer_instance

def sectionRingEquiv (D : Set X) (W : Opens D) :
    SectionRing (E := E) D W ≃+* Completion (E := E) D W where
  toFun a := a
  invFun a := a
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def sectionRingRestriction (D : Set X) {W Z : Opens D} (i : W ⟶ Z) :
    SectionRing (E := E) D Z →+* SectionRing (E := E) D W where
  toFun a := completionRestriction (E := E) D i a
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def toSectionUnit {D : Set X} {W : Opens D} (u : (Completion (E := E) D W)ˣ) :
    (SectionRing (E := E) D W)ˣ where
  val := u.val
  inv := u.inv
  val_inv := u.val_inv
  inv_val := u.inv_val

def familyModule : Module (SectionRing (E := E) C U) (∀ r, SectionRing (E := E) C (V r)) :=
  restrictionFamilyModule (SectionRing (E := E) C U)
    (fun r => SectionRing (E := E) C (V r))
    (fun r => sectionRingRestriction (E := E) C (homOfLE (hsub r)))

def TwistedFamily (t : ∀ r s, (SectionRing (E := E) C (V r ⊓ V s))ˣ)
    (f : ∀ r, SectionRing (E := E) C (V r)) : Prop :=
  ∀ r s (p : C) (hr : p ∈ V r) (hs : p ∈ V s) n,
    unitJetAt (E := E) (t r s) n ⟨p, hr, hs⟩ * ((f r).val n).val ⟨p, hr⟩ =
      ((f s).val n).val ⟨p, hs⟩

def descentSubmodule (t : ∀ r s, (SectionRing (E := E) C (V r ⊓ V s))ˣ) :
    letI := familyModule (E := E) C U V hsub
    Submodule (SectionRing (E := E) C U) (∀ r, SectionRing (E := E) C (V r)) := by
  letI := familyModule (E := E) C U V hsub
  exact {
  carrier := {f | TwistedFamily (E := E) C V t f}
  zero_mem' := by intro r s p hr hs n; exact mul_zero _
  add_mem' := by
    intro f g hf hg r s p hr hs n
    change unitJetAt (E := E) (t r s) n ⟨p, hr, hs⟩ *
      (((f r).val n).val ⟨p, hr⟩ + ((g r).val n).val ⟨p, hr⟩) =
      ((f s).val n).val ⟨p, hs⟩ + ((g s).val n).val ⟨p, hs⟩
    rw [mul_add, hf r s p hr hs n, hg r s p hr hs n]
  smul_mem' := by
    intro a f hf r s p hr hs n
    change unitJetAt (E := E) (t r s) n ⟨p, hr, hs⟩ *
      (((a.val n).val ⟨p, hsub r hr⟩) * ((f r).val n).val ⟨p, hr⟩) =
      ((a.val n).val ⟨p, hsub s hs⟩) * ((f s).val n).val ⟨p, hs⟩
    rw [← hf r s p hr hs n]
    exact mul_left_comm _ _ _
  }

abbrev DescentSection (t : ∀ r s, (SectionRing (E := E) C (V r ⊓ V s))ˣ) :=
  ↥(descentSubmodule (E := E) C U V hsub t)

def UnitDescentEquation (t : ∀ r s, (SectionRing (E := E) C (V r ⊓ V s))ˣ)
    (u : ∀ r, (SectionRing (E := E) C (V r))ˣ) : Prop :=
  ∀ r s (p : C) (hr : p ∈ V r) (hs : p ∈ V s) n,
    unitJetAt (E := E) (u r) n ⟨p, hr⟩ =
      unitJetAt (E := E) (t r s) n ⟨p, hr, hs⟩ * unitJetAt (E := E) (u s) n ⟨p, hs⟩

theorem jet_inv_val {W : Opens C} (u : (SectionRing (E := E) C W)ˣ) (n : ℕ) (p : W) :
    unitJetAt (E := E) (u⁻¹) n p * unitJetAt (E := E) u n p = 1 :=
  congrArg (fun a : SectionRing (E := E) C W => (a.val n).val p) (Units.inv_mul u)

theorem jet_val_inv {W : Opens C} (u : (SectionRing (E := E) C W)ˣ) (n : ℕ) (p : W) :
    unitJetAt (E := E) u n p * unitJetAt (E := E) (u⁻¹) n p = 1 :=
  congrArg (fun a : SectionRing (E := E) C W => (a.val n).val p) (Units.mul_inv u)

variable (t : ∀ r s, (SectionRing (E := E) C (V r ⊓ V s))ˣ)
  (u : ∀ r, (SectionRing (E := E) C (V r))ˣ)
  (hu : UnitDescentEquation (E := E) C V t u)

include hu in
theorem twisted_iff_normalized_matching (f : ∀ r, SectionRing (E := E) C (V r)) :
    TwistedFamily (E := E) C V t f ↔ MatchingSections (E := E) C V (fun r => (u r).val * f r) := by
  constructor
  · intro hf r s p hr hs n
    exact (weighted_equation_iff _ _ _ _ _ _
      (jet_inv_val (E := E) C (u s) n ⟨p, hs⟩) (hu r s p hr hs n)).mp (hf r s p hr hs n)
  · intro hf r s p hr hs n
    exact (weighted_equation_iff _ _ _ _ _ _
      (jet_inv_val (E := E) C (u s) n ⟨p, hs⟩) (hu r s p hr hs n)).mpr (hf r s p hr hs n)

def globalToFamily :
    letI := familyModule (E := E) C U V hsub
    SectionRing (E := E) C U →ₗ[SectionRing (E := E) C U]
    (∀ r, SectionRing (E := E) C (V r)) :=
  restrictionFamilyLinear (SectionRing (E := E) C U)
    (fun r => SectionRing (E := E) C (V r))
    (fun r => sectionRingRestriction (E := E) C (homOfLE (hsub r)))
    (fun r => (u r).inv)

include hu in
theorem globalToFamily_mem (a : SectionRing (E := E) C U) :
    globalToFamily (E := E) C U V hsub u a ∈ descentSubmodule (E := E) C U V hsub t := by
  apply (twisted_iff_normalized_matching (E := E) C V t u hu _).mpr
  intro r s p hr hs n
  change unitJetAt (E := E) (u r) n ⟨p, hr⟩ *
    (unitJetAt (E := E) ((u r)⁻¹) n ⟨p, hr⟩ * (a.val n).val ⟨p, hsub r hr⟩) =
    unitJetAt (E := E) (u s) n ⟨p, hs⟩ *
    (unitJetAt (E := E) ((u s)⁻¹) n ⟨p, hs⟩ * (a.val n).val ⟨p, hsub s hs⟩)
  rw [← mul_assoc, jet_val_inv, one_mul, ← mul_assoc, jet_val_inv, one_mul]

def globalToDescent :
    letI := familyModule (E := E) C U V hsub
    SectionRing (E := E) C U →ₗ[SectionRing (E := E) C U]
    DescentSection (E := E) C U V hsub t := by
  letI := familyModule (E := E) C U V hsub
  exact (globalToFamily (E := E) C U V hsub u).codRestrict
    (descentSubmodule (E := E) C U V hsub t)
    (globalToFamily_mem (E := E) C U V hsub t u hu)

variable (hcover : ∀ p : U, ∃ r, p.val ∈ V r)

include hcover in
theorem globalToDescent_injective :
    Function.Injective (globalToDescent (E := E) C U V hsub t u hu) := by
  intro a b he
  apply completion_ext_of_cover (E := E) C U V hsub hcover a b
  intro r
  have h := congrArg (fun f : DescentSection (E := E) C U V hsub t => (u r).val * f.val r) he
  change (u r).val * ((u r).inv * _) = (u r).val * ((u r).inv * _) at h
  have hr : sectionRingRestriction (E := E) C (homOfLE (hsub r)) a =
      sectionRingRestriction (E := E) C (homOfLE (hsub r)) b := by
    simpa only [← mul_assoc, (u r).val_inv, one_mul] using h
  exact congrArg (sectionRingEquiv (E := E) C (V r)) hr

include hcover in
theorem globalToDescent_surjective :
    Function.Surjective (globalToDescent (E := E) C U V hsub t u hu) := by
  intro f
  have hf := (twisted_iff_normalized_matching (E := E) C V t u hu f.val).mp f.property
  let a : SectionRing (E := E) C U :=
    glueCompletion (E := E) C U V hsub hcover (fun r => (u r).val * f.val r) hf
  have ha (r : R) : sectionRingRestriction (E := E) C (homOfLE (hsub r)) a =
      (u r).val * f.val r := by
    apply (sectionRingEquiv (E := E) C (V r)).injective
    exact glueCompletion_restrict (E := E) C U V hsub hcover _ hf r
  refine ⟨a, ?_⟩
  apply Subtype.ext
  funext r
  change (u r).inv * sectionRingRestriction (E := E) C (homOfLE (hsub r)) a = f.val r
  rw [ha r]
  rw [← mul_assoc, (u r).inv_val, one_mul]

def globalDescentEquiv :
    letI := familyModule (E := E) C U V hsub
    SectionRing (E := E) C U ≃ₗ[SectionRing (E := E) C U]
    DescentSection (E := E) C U V hsub t := by
  letI := familyModule (E := E) C U V hsub
  exact LinearEquiv.ofBijective (globalToDescent (E := E) C U V hsub t u hu)
    ⟨globalToDescent_injective (E := E) C U V hsub t u hu hcover,
      globalToDescent_surjective (E := E) C U V hsub t u hu hcover⟩

theorem globalDescentEquiv_local (a : SectionRing (E := E) C U) (r : R) :
    (globalDescentEquiv (E := E) C U V hsub t u hu hcover a).val r =
      (u r).inv * sectionRingRestriction (E := E) C (homOfLE (hsub r)) a := rfl

end
end Ueda.Formal
