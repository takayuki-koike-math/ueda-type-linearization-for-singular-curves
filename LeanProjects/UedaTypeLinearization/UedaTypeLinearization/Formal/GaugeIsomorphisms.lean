module

public import UedaTypeLinearization.FormalSheafCriteriaAssembly

/-! Unit changes give actual isomorphisms between two formal descent sheaves. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Formal.Descent
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

def scaleFamilyEquiv {K : Type*} (A : Type*) [CommRing A]
    (B : K → Type*) [∀ k, CommRing (B k)] (res : ∀ k, A →+* B k)
    (u : ∀ k, (B k)ˣ) :
    letI := restrictionFamilyModule A B res
    (∀ k, B k) ≃ₗ[A] (∀ k, B k) := by
  letI := restrictionFamilyModule A B res
  exact {
    toFun f k := (u k).val * f k
    invFun f k := (u k).inv * f k
    left_inv f := by
      funext k
      change (u k).inv * ((u k).val * f k) = f k
      rw [← mul_assoc, (u k).inv_val, one_mul]
    right_inv f := by
      funext k
      change (u k).val * ((u k).inv * f k) = f k
      rw [← mul_assoc, (u k).val_inv, one_mul]
    map_add' f g := by funext k; exact mul_add _ _ _
    map_smul' a f := by funext k; exact mul_left_comm _ _ _ }

def restrictLinearEquiv {A M N : Type*} [CommRing A]
    [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N]
    (e : M ≃ₗ[A] N) (p : Submodule A M) (q : Submodule A N)
    (h : ∀ x, x ∈ p ↔ e x ∈ q) : p ≃ₗ[A] q where
  toFun x := ⟨e x.val, (h x.val).mp x.property⟩
  invFun y := ⟨e.symm y.val, (h _).mpr (by simpa only [e.apply_symm_apply] using y.property)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (e.map_add x.val y.val)
  map_smul' a x := Subtype.ext (e.map_smul a x.val)

variable {E X R : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  (C : Set X) (W : R → Opens C)
  (a b : ∀ r s, (SectionRing (E := E) C (W r ⊓ W s))ˣ)

def GaugeEquation (u : ∀ r, (SectionRing (E := E) C (W r))ˣ) : Prop :=
  ∀ r s (p : C) (hr : p ∈ W r) (hs : p ∈ W s) n,
    unitJetAt (E := E) (b r s) n ⟨p, hr, hs⟩ * unitJetAt (E := E) (u r) n ⟨p, hr⟩ =
      unitJetAt (E := E) (u s) n ⟨p, hs⟩ * unitJetAt (E := E) (a r s) n ⟨p, hr, hs⟩

variable (u : ∀ r, (SectionRing (E := E) C (W r))ˣ)
  (hu : GaugeEquation C W a b u)

include hu in
theorem gauge_matching_iff (U : Opens C) (f : ∀ r, SectionRing (E := E) C (onOpen C W U r)) :
    TwistedFamily (E := E) C (onOpen C W U) (transitionOn C W a U) f ↔
      TwistedFamily (E := E) C (onOpen C W U) (transitionOn C W b U)
        (fun r => (unitsOn C W u U r).val * f r) := by
  have hp (r s : R) (p : C) (hr : p ∈ onOpen C W U r) (hs : p ∈ onOpen C W U s) n :
      unitJetAt (E := E) (a r s) n ⟨p, hr.2, hs.2⟩ * ((f r).val n).val ⟨p, hr⟩ =
        ((f s).val n).val ⟨p, hs⟩ ↔
      unitJetAt (E := E) (b r s) n ⟨p, hr.2, hs.2⟩ *
        (unitJetAt (E := E) (u r) n ⟨p, hr.2⟩ * ((f r).val n).val ⟨p, hr⟩) =
        unitJetAt (E := E) (u s) n ⟨p, hs.2⟩ * ((f s).val n).val ⟨p, hs⟩ := by
    have he := (hu r s p hr.2 hs.2 n).trans (mul_comm _ _)
    have hh := weighted_equation_iff _ _ _ _ (((f r).val n).val ⟨p, hr⟩)
      (((f s).val n).val ⟨p, hs⟩)
      (jet_inv_val (E := E) C (u s) n ⟨p, hs.2⟩) he
    simpa only [mul_assoc] using hh
  constructor
  · intro hf r s p hr hs n; exact (hp r s p hr hs n).mp (hf r s p hr hs n)
  · intro hf r s p hr hs n; exact (hp r s p hr hs n).mpr (hf r s p hr hs n)

def sectionGaugeEquiv (U : Opens C) :
    Sections C W a U ≃ₗ[SectionRing (E := E) C U] Sections C W b U := by
  letI := familyModule (E := E) C U (onOpen C W U) (fun _ => inf_le_left)
  exact restrictLinearEquiv
    (scaleFamilyEquiv (SectionRing (E := E) C U)
      (fun r => SectionRing (E := E) C (onOpen C W U r))
      (fun r => sectionRingRestriction (E := E) C (homOfLE (show U ⊓ W r ≤ U from inf_le_left)))
      (unitsOn C W u U))
    (descentSubmodule (E := E) C U (onOpen C W U) (fun _ => inf_le_left) (transitionOn C W a U))
    (descentSubmodule (E := E) C U (onOpen C W U) (fun _ => inf_le_left) (transitionOn C W b U))
    (gauge_matching_iff C W a b u hu U)

theorem sectionGaugeEquiv_naturality {U V : Opens C} (i : U ⟶ V) (f : Sections C W a V) :
    restrict C W b i (sectionGaugeEquiv C W a b u hu V f) =
      sectionGaugeEquiv C W a b u hu U (restrict C W a i f) := rfl

def gaugePresheafIso : modulePresheaf C W a ≅ modulePresheaf C W b :=
  PresheafOfModules.isoMk (fun U => (sectionGaugeEquiv C W a b u hu U.unop).toModuleIso)
    (by intro U V i; rfl)

def gaugeSheafIso : moduleSheaf C W a ≅ moduleSheaf C W b where
  hom := ⟨(gaugePresheafIso C W a b u hu).hom⟩
  inv := ⟨(gaugePresheafIso C W a b u hu).inv⟩
  hom_inv_id := by apply SheafOfModules.hom_ext; exact (gaugePresheafIso C W a b u hu).hom_inv_id
  inv_hom_id := by apply SheafOfModules.hom_ext; exact (gaugePresheafIso C W a b u hu).inv_hom_id

theorem gaugeSheafIso_formula (U : Opens C) (f : Sections C W a U) (r : R) :
    (((gaugeSheafIso C W a b u hu).hom.val.app (op U)) f).val r =
      (unitsOn C W u U r).val * f.val r := rfl

end
end Ueda.Formal.Descent
