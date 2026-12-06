module

public import UedaTypeLinearization.OrdinaryGluing.DescentIsoUnits


/-! Unit changes give actual isomorphisms between two ordinary descent sheaves. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.OrdinaryGluing.Descent
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option synthInstance.maxHeartbeats 200000
set_option Elab.async false
set_option maxHeartbeats 700000

variable {X R : Type}
  [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  (C : Set X) (W : R → Opens C)
  (a b : ∀ r s, (SectionRing C (W r ⊓ W s))ˣ)

def GaugeEquation (u : ∀ r, (SectionRing C (W r))ˣ) : Prop :=
  ∀ r s (p : C) (hr : p ∈ W r) (hs : p ∈ W s),
    unitAt (b r s) ⟨p, hr, hs⟩ * unitAt (u r) ⟨p, hr⟩ =
      unitAt (u s) ⟨p, hs⟩ * unitAt (a r s) ⟨p, hr, hs⟩

variable (u : ∀ r, (SectionRing C (W r))ˣ)
  (hu : GaugeEquation C W a b u)

include hu in
theorem gauge_matching_iff (U : Opens C) (f : ∀ r, SectionRing C (onOpen C W U r)) :
    TwistedFamily C (onOpen C W U) (transitionOn C W a U) f ↔
      TwistedFamily C (onOpen C W U) (transitionOn C W b U)
        (fun r => (unitsOn C W u U r).val * f r) := by
  have hp (r s : R) (p : C) (hr : p ∈ onOpen C W U r) (hs : p ∈ onOpen C W U s)  :
      unitAt (a r s) ⟨p, hr.2, hs.2⟩ * (f r).val ⟨p, hr⟩ =
        (f s).val ⟨p, hs⟩ ↔
      unitAt (b r s) ⟨p, hr.2, hs.2⟩ *
        (unitAt (u r) ⟨p, hr.2⟩ * (f r).val ⟨p, hr⟩) =
        unitAt (u s) ⟨p, hs.2⟩ * (f s).val ⟨p, hs⟩ := by
    have he := (hu r s p hr.2 hs.2).trans (mul_comm _ _)
    have hh := Formal.weighted_equation_iff _ _ _ _ ((f r).val ⟨p, hr⟩)
      ((f s).val ⟨p, hs⟩)
      (point_inv_val C (u s) ⟨p, hs.2⟩) he
    simpa only [mul_assoc] using hh
  constructor
  · intro hf r s p hr hs ; exact (hp r s p hr hs).mp (hf r s p hr hs)
  · intro hf r s p hr hs ; exact (hp r s p hr hs).mpr (hf r s p hr hs)

def sectionGaugeEquiv (U : Opens C) :
    Sections C W a U ≃ₗ[SectionRing C U] Sections C W b U := by
  letI := familyModule C U (onOpen C W U) (fun _ => inf_le_left)
  exact Formal.Descent.restrictLinearEquiv
    (Formal.Descent.scaleFamilyEquiv (SectionRing C U)
      (fun r => SectionRing C (onOpen C W U r))
      (fun r => sectionRingRestriction C (homOfLE (show U ⊓ W r ≤ U from inf_le_left)))
      (unitsOn C W u U))
    (descentSubmodule C U (onOpen C W U) (fun _ => inf_le_left) (transitionOn C W a U))
    (descentSubmodule C U (onOpen C W U) (fun _ => inf_le_left) (transitionOn C W b U))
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
end Ueda.OrdinaryGluing.Descent
