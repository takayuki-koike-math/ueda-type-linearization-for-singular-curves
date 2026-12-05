module

public import UedaTypeLinearization.Formal.DescentModules

/-! Canonical Cartier/normal descent modules on the actual formal
completion: the local atlas comparison now induces an isomorphism of
global modules of sections. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {X J R : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1)}
  {hthin : interior P.Z = ∅}

def moduleRestriction (C : Set X) {U V : Opens C} (i : U ⟶ V) :
    ModuleRing C V →+* ModuleRing C U where
  toFun a := completionRestriction (E := ℂ × ℂ) C i a
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem moduleRestriction_naturality (C : Set X) {U V : Opens C} (i : U ⟶ V)
    (e : RankOneAut (ModuleRing C V)) (a : ModuleRing C V) :
    moduleRestriction C i (e a) =
      restrictRankOne (R := ModuleRing C V) (S := ModuleRing C U)
        (moduleRestriction C i) e (moduleRestriction C i a) :=
  restrictRankOne_naturality (moduleRestriction C i) e a

theorem moduleRestriction_units (C : Set X) {U V : Opens C} (i : U ⟶ V)
    (u : (Completion (E := ℂ × ℂ) C V)ˣ) :
    Units.map (moduleRestriction C i).toMonoidHom (toModuleUnit u) =
      toModuleUnit (Units.map (completionRestriction (E := ℂ × ℂ) C i).toMonoidHom u) := rfl

namespace BundleTrivialization
variable (H : BundleTrivialization P hthin R)

def formalOpen (r : R) : Opens P.Z := Conormal.centerOpen P.Z (H.domain r) (H.isOpen r)

theorem formalOpen_covers (p : (⊤ : Opens P.Z)) : ∃ r, p.val ∈ H.formalOpen r := by
  obtain ⟨r, hr⟩ := mem_iUnion.mp (H.covers p.val.property)
  exact ⟨r, hr⟩

def descentTransition (r s : R) :
    (SectionRing (E := ℂ × ℂ) P.Z (H.formalOpen r ⊓ H.formalOpen s))ˣ :=
  toSectionUnit (comparisonOnRefinement P H.domain H.isOpen hthin H.source H.subordinate r s)

def descentCoefficient (r : R) : (SectionRing (E := ℂ × ℂ) P.Z (H.formalOpen r))ˣ :=
  toSectionUnit (H.coefficient r)

theorem descentEquation :
    UnitDescentEquation (E := ℂ × ℂ) P.Z H.formalOpen H.descentTransition H.descentCoefficient := by
  intro r s p hr hs n
  exact H.equation n r s ⟨p.val, p.property, hr, hs⟩

def globalSectionEquiv :
    letI := familyModule (E := ℂ × ℂ) P.Z ⊤ H.formalOpen (fun _ => le_top)
    SectionRing (E := ℂ × ℂ) P.Z ⊤ ≃ₗ[SectionRing (E := ℂ × ℂ) P.Z ⊤]
      DescentSection (E := ℂ × ℂ) P.Z ⊤ H.formalOpen (fun _ => le_top) H.descentTransition :=
  globalDescentEquiv (E := ℂ × ℂ) P.Z ⊤ H.formalOpen (fun _ => le_top) H.descentTransition
    H.descentCoefficient H.descentEquation H.formalOpen_covers

theorem globalSectionEquiv_local (a : SectionRing (E := ℂ × ℂ) P.Z ⊤) (r : R) :
    (H.globalSectionEquiv a).val r = (H.descentCoefficient r).inv *
      sectionRingRestriction (E := ℂ × ℂ) P.Z
        (homOfLE (show H.formalOpen r ≤ ⊤ from le_top)) a := rfl

end BundleTrivialization

def ModuleTrivialization.globalSectionEquiv (H : ModuleTrivialization P hthin R) :=
  H.toBundleTrivialization.globalSectionEquiv

end
end Ueda.Formal
