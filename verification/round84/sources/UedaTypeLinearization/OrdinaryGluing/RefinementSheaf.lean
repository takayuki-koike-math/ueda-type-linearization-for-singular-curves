module

public import UedaTypeLinearization.OrdinaryGluing.RefinementSections


/-! Canonical natural isomorphisms induced by a covering refinement. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.OrdinaryGluing.Descent.Refinement
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option synthInstance.maxHeartbeats 200000
set_option Elab.async false
set_option maxHeartbeats 700000
variable {X R S : Type}
  [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  {C : Set X} {W : R → Opens C} {V : S → Opens C}
  (F : Refinement C W V)
  (t : ∀ r s, (SectionRing C (W r ⊓ W s))ˣ)
  (ht : CocycleLaw C W t)

include ht in
theorem transition_cocycle : CocycleLaw C V (F.transition t) :=
  fun r s k p hr hs hk  => ht (F.source r) (F.source s) (F.source k) p
    (F.subordinate r hr) (F.subordinate s hs) (F.subordinate k hk)

def sectionEquiv (U : Opens C) : Sections C W t U ≃ₗ[SectionRing C U]
    Sections C V (F.transition t) U :=
  LinearEquiv.ofBijective (F.linear t U) (F.linear_bijective t ht U)

theorem sectionEquiv_naturality {U Z : Opens C} (i : U ⟶ Z) (f : Sections C W t Z) :
    restrict C V (F.transition t) i (F.sectionEquiv t ht Z f) =
      F.sectionEquiv t ht U (restrict C W t i f) := rfl

def presheafIso : modulePresheaf C W t ≅ modulePresheaf C V (F.transition t) :=
  PresheafOfModules.isoMk (fun U => (F.sectionEquiv t ht U.unop).toModuleIso)
    (by intro U Z i; rfl)

def sheafIso : moduleSheaf C W t ≅ moduleSheaf C V (F.transition t) where
  hom := ⟨(F.presheafIso t ht).hom⟩
  inv := ⟨(F.presheafIso t ht).inv⟩
  hom_inv_id := by apply SheafOfModules.hom_ext; exact (F.presheafIso t ht).hom_inv_id
  inv_hom_id := by apply SheafOfModules.hom_ext; exact (F.presheafIso t ht).inv_hom_id

theorem sheafIso_formula (U : Opens C) (f : Sections C W t U) (s : S) :
    (((F.sheafIso t ht).hom.val.app (op U)) f).val s =
      sectionRingRestriction C
        (homOfLE (show U ⊓ V s ≤ U ⊓ W (F.source s) from
          fun _ h => ⟨h.1, F.subordinate s h.2⟩)) (f.val (F.source s)) := rfl

include ht in
theorem triviality_iff :
    Nonempty (SheafOfModules.unit (sectionRingSheaf C) ≅ moduleSheaf C W t) ↔
    Nonempty (SheafOfModules.unit (sectionRingSheaf C) ≅ moduleSheaf C V (F.transition t)) :=
 ⟨fun ⟨e⟩ => ⟨e ≪≫ F.sheafIso t ht⟩, fun ⟨e⟩ => ⟨e ≪≫ (F.sheafIso t ht).symm⟩⟩

end
end Ueda.OrdinaryGluing.Descent.Refinement
