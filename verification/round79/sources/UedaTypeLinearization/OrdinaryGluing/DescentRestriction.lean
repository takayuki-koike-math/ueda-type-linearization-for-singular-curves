module

public import UedaTypeLinearization.OrdinaryGluing.DescentModules


/-! Restriction of actual twisted ordinary sections to arbitrary open sets. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.OrdinaryGluing.Descent
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option synthInstance.maxHeartbeats 200000
set_option Elab.async false
set_option maxHeartbeats 500000
variable {X R : Type}
  [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  (C : Set X) (W : R → Opens C)

abbrev onOpen (U : Opens C) (r : R) : Opens C := U ⊓ W r

def transitionOn (t : ∀ r s, (SectionRing C (W r ⊓ W s))ˣ)
    (U : Opens C) (r s : R) :
    (SectionRing C (onOpen C W U r ⊓ onOpen C W U s))ˣ :=
  Units.map (sectionRingRestriction C
    (homOfLE (show (U ⊓ W r) ⊓ (U ⊓ W s) ≤ W r ⊓ W s from
      fun _ h => ⟨h.1.2, h.2.2⟩))).toMonoidHom (t r s)

abbrev Sections (t : ∀ r s, (SectionRing C (W r ⊓ W s))ˣ) (U : Opens C) :=
  DescentSection C U (onOpen C W U) (fun _ => inf_le_left)
    (transitionOn C W t U)

variable (t : ∀ r s, (SectionRing C (W r ⊓ W s))ˣ)

def restrict {U V : Opens C} (i : U ⟶ V) :
    Sections C W t V →ₛₗ[sectionRingRestriction C i] Sections C W t U := by
  letI := familyModule C U (onOpen C W U) (fun _ => inf_le_left)
  letI := familyModule C V (onOpen C W V) (fun _ => inf_le_left)
  exact {
    toFun f := ⟨fun r => sectionRingRestriction C
      (homOfLE (show U ⊓ W r ≤ V ⊓ W r from fun _ h => ⟨i.le h.1, h.2⟩)) (f.val r), by
        intro r s p hr hs
        exact f.property r s p ⟨i.le hr.1, hr.2⟩ ⟨i.le hs.1, hs.2⟩ ⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

theorem restrict_id (U : Opens C) (f : Sections C W t U) :
    restrict C W t (𝟙 U) f = f := by
  apply Subtype.ext
  funext r
  apply Subtype.ext
  funext p
  rfl

theorem restrict_comp {U V Z : Opens C} (i : U ⟶ V) (j : V ⟶ Z)
    (f : Sections C W t Z) :
    restrict C W t (i ≫ j) f = restrict C W t i (restrict C W t j f) := rfl

def unitsOn (u : ∀ r, (SectionRing C (W r))ˣ) (U : Opens C) (r : R) :
    (SectionRing C (onOpen C W U r))ˣ :=
  Units.map (sectionRingRestriction C
    (homOfLE (show U ⊓ W r ≤ W r from inf_le_right))).toMonoidHom (u r)

theorem equationOn (u : ∀ r, (SectionRing C (W r))ˣ)
    (hu : UnitDescentEquation C W t u) (U : Opens C) :
    UnitDescentEquation C (onOpen C W U) (transitionOn C W t U) (unitsOn C W u U) :=
  fun r s p hr hs  => hu r s p hr.2 hs.2

variable (hcover : ∀ p : C, ∃ r, p ∈ W r)
  (u : ∀ r, (SectionRing C (W r))ˣ)
  (hu : UnitDescentEquation C W t u)

def onOpenCover (U : Opens C) (p : U) : ∃ r, p.val ∈ onOpen C W U r := by
  obtain ⟨r, hr⟩ := hcover p.val
  exact ⟨r, p.property, hr⟩

def sectionEquiv (U : Opens C) :
    SectionRing C U ≃ₗ[SectionRing C U] Sections C W t U :=
  globalDescentEquiv C U (onOpen C W U) (fun _ => inf_le_left)
    (transitionOn C W t U) (unitsOn C W u U) (equationOn C W t u hu U)
    (onOpenCover C W hcover U)

theorem sectionEquiv_naturality {U V : Opens C} (i : U ⟶ V)
    (a : SectionRing C V) :
    restrict C W t i (sectionEquiv C W t hcover u hu V a) =
      sectionEquiv C W t hcover u hu U (sectionRingRestriction C i a) := rfl

end
end Ueda.OrdinaryGluing.Descent
