module

public import UedaTypeLinearization.FormalDescentAssembly

/-! Restriction of actual twisted formal sections to arbitrary open sets. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Formal.Descent
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {E X R : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  (C : Set X) (W : R → Opens C)

abbrev onOpen (U : Opens C) (r : R) : Opens C := U ⊓ W r

def transitionOn (t : ∀ r s, (SectionRing (E := E) C (W r ⊓ W s))ˣ)
    (U : Opens C) (r s : R) :
    (SectionRing (E := E) C (onOpen C W U r ⊓ onOpen C W U s))ˣ :=
  Units.map (sectionRingRestriction (E := E) C
    (homOfLE (show (U ⊓ W r) ⊓ (U ⊓ W s) ≤ W r ⊓ W s from
      fun _ h => ⟨h.1.2, h.2.2⟩))).toMonoidHom (t r s)

abbrev Sections (t : ∀ r s, (SectionRing (E := E) C (W r ⊓ W s))ˣ) (U : Opens C) :=
  DescentSection (E := E) C U (onOpen C W U) (fun _ => inf_le_left)
    (transitionOn C W t U)

variable (t : ∀ r s, (SectionRing (E := E) C (W r ⊓ W s))ˣ)

def restrict {U V : Opens C} (i : U ⟶ V) :
    Sections C W t V →ₛₗ[sectionRingRestriction (E := E) C i] Sections C W t U := by
  letI := familyModule (E := E) C U (onOpen C W U) (fun _ => inf_le_left)
  letI := familyModule (E := E) C V (onOpen C W V) (fun _ => inf_le_left)
  exact {
    toFun f := ⟨fun r => sectionRingRestriction (E := E) C
      (homOfLE (show U ⊓ W r ≤ V ⊓ W r from fun _ h => ⟨i.le h.1, h.2⟩)) (f.val r), by
        intro r s p hr hs n
        exact f.property r s p ⟨i.le hr.1, hr.2⟩ ⟨i.le hs.1, hs.2⟩ n⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

theorem restrict_id (U : Opens C) (f : Sections C W t U) :
    restrict C W t (𝟙 U) f = f := by
  apply Subtype.ext
  funext r
  apply Subtype.ext
  funext n
  apply Subtype.ext
  funext p
  rfl

theorem restrict_comp {U V Z : Opens C} (i : U ⟶ V) (j : V ⟶ Z)
    (f : Sections C W t Z) :
    restrict C W t (i ≫ j) f = restrict C W t i (restrict C W t j f) := rfl

def unitsOn (u : ∀ r, (SectionRing (E := E) C (W r))ˣ) (U : Opens C) (r : R) :
    (SectionRing (E := E) C (onOpen C W U r))ˣ :=
  Units.map (sectionRingRestriction (E := E) C
    (homOfLE (show U ⊓ W r ≤ W r from inf_le_right))).toMonoidHom (u r)

theorem equationOn (u : ∀ r, (SectionRing (E := E) C (W r))ˣ)
    (hu : UnitDescentEquation (E := E) C W t u) (U : Opens C) :
    UnitDescentEquation (E := E) C (onOpen C W U) (transitionOn C W t U) (unitsOn C W u U) :=
  fun r s p hr hs n => hu r s p hr.2 hs.2 n

variable (hcover : ∀ p : C, ∃ r, p ∈ W r)
  (u : ∀ r, (SectionRing (E := E) C (W r))ˣ)
  (hu : UnitDescentEquation (E := E) C W t u)

def onOpenCover (U : Opens C) (p : U) : ∃ r, p.val ∈ onOpen C W U r := by
  obtain ⟨r, hr⟩ := hcover p.val
  exact ⟨r, p.property, hr⟩

def sectionEquiv (U : Opens C) :
    SectionRing (E := E) C U ≃ₗ[SectionRing (E := E) C U] Sections C W t U :=
  globalDescentEquiv (E := E) C U (onOpen C W U) (fun _ => inf_le_left)
    (transitionOn C W t U) (unitsOn C W u U) (equationOn C W t u hu U)
    (onOpenCover C W hcover U)

theorem sectionEquiv_naturality {U V : Opens C} (i : U ⟶ V)
    (a : SectionRing (E := E) C V) :
    restrict C W t i (sectionEquiv C W t hcover u hu V a) =
      sectionEquiv C W t hcover u hu U (sectionRingRestriction (E := E) C i a) := rfl

end
end Ueda.Formal.Descent
