module

public import UedaTypeLinearization.Formal.DescentLocalFrames

/-! Recover the unit coboundary from an actual module-sheaf isomorphism. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Formal.Descent
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {E X R : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  (C : Set X) (W : R → Opens C)
  (t : ∀ r s, (SectionRing (E := E) C (W r ⊓ W s))ˣ)
  (ht : CocycleLaw C W t)
  (e : SheafOfModules.unit (sectionRingSheaf (E := E) C) ≅ moduleSheaf C W t)

def componentEquiv (U : Opens C) :
    SectionRing (E := E) C U ≃ₗ[SectionRing (E := E) C U] Sections C W t U :=
  ((SheafOfModules.evaluation (R := sectionRingSheaf (E := E) C) (op U)).mapIso e).toLinearEquiv

def extractedUnits (r : R) : (SectionRing (E := E) C (W r))ˣ :=
  rankOneUnit ((localEquiv C W t ht r).trans (componentEquiv C W t e (W r)).symm)

theorem extractedUnits_val (r : R) :
    (extractedUnits C W t ht e r).val =
      (e.inv.val.app (op (W r))) (localFrame C W t ht r) := rfl

theorem inverse_naturality {U V : Opens C} (i : U ⟶ V) (f : Sections C W t V) :
    sectionRingRestriction (E := E) C i ((e.inv.val.app (op V)) f) =
      (e.inv.val.app (op U)) (restrict C W t i f) :=
  (PresheafOfModules.naturality_apply e.inv.val i.op f).symm

theorem extractedUnits_equation :
    UnitDescentEquation (E := E) C W t (extractedUnits C W t ht e) := by
  intro r s p hr hs n
  let i : W r ⊓ W s ⟶ W r := homOfLE inf_le_left
  let j : W r ⊓ W s ⟶ W s := homOfLE inf_le_right
  have he : sectionRingRestriction (E := E) C i (extractedUnits C W t ht e r).val =
      (t r s).val * sectionRingRestriction (E := E) C j (extractedUnits C W t ht e s).val := by
    rw [extractedUnits_val, extractedUnits_val, inverse_naturality, inverse_naturality]
    rw [localFrame_overlap]
    exact (e.inv.val.app (op (W r ⊓ W s))).hom.map_smul (t r s).val _
  exact congrArg (fun a : SectionRing (E := E) C (W r ⊓ W s) => (a.val n).val ⟨p, hr, hs⟩) he

include ht in
theorem sheafIso_iff_cochain (hcover : ∀ p : C, ∃ r, p ∈ W r) :
    Nonempty (SheafOfModules.unit (sectionRingSheaf (E := E) C) ≅ moduleSheaf C W t) ↔
      ∃ u : ∀ r, (SectionRing (E := E) C (W r))ˣ, UnitDescentEquation (E := E) C W t u := by
  constructor
  · rintro ⟨e⟩
    exact ⟨extractedUnits C W t ht e, extractedUnits_equation C W t ht e⟩
  · rintro ⟨u, hu⟩
    exact ⟨moduleSheafIso C W t hcover u hu⟩

end
end Ueda.Formal.Descent
