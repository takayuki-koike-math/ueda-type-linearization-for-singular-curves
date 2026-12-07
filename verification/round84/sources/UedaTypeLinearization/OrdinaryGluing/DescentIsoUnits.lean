module

public import UedaTypeLinearization.OrdinaryGluing.DescentLocalFrames


/-! Recover the unit coboundary from an actual module-sheaf isomorphism. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.OrdinaryGluing.Descent
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option synthInstance.maxHeartbeats 200000
set_option Elab.async false
set_option maxHeartbeats 600000
variable {X R : Type}
  [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  (C : Set X) (W : R → Opens C)
  (t : ∀ r s, (SectionRing C (W r ⊓ W s))ˣ)
  (ht : CocycleLaw C W t)
  (e : SheafOfModules.unit (sectionRingSheaf C) ≅ moduleSheaf C W t)

def componentEquiv (U : Opens C) :
    SectionRing C U ≃ₗ[SectionRing C U] Sections C W t U :=
  ((SheafOfModules.evaluation (R := sectionRingSheaf C) (op U)).mapIso e).toLinearEquiv

def extractedUnits (r : R) : (SectionRing C (W r))ˣ :=
  Formal.rankOneUnit ((localEquiv C W t ht r).trans (componentEquiv C W t e (W r)).symm)

theorem extractedUnits_val (r : R) :
    (extractedUnits C W t ht e r).val =
      (e.inv.val.app (op (W r))) (localFrame C W t ht r) := rfl

theorem inverse_naturality {U V : Opens C} (i : U ⟶ V) (f : Sections C W t V) :
    sectionRingRestriction C i ((e.inv.val.app (op V)) f) =
      (e.inv.val.app (op U)) (restrict C W t i f) :=
  (PresheafOfModules.naturality_apply e.inv.val i.op f).symm

theorem extractedUnits_equation :
    UnitDescentEquation C W t (extractedUnits C W t ht e) := by
  intro r s p hr hs
  let i : W r ⊓ W s ⟶ W r := homOfLE inf_le_left
  let j : W r ⊓ W s ⟶ W s := homOfLE inf_le_right
  have he : sectionRingRestriction C i (extractedUnits C W t ht e r).val =
      (t r s).val * sectionRingRestriction C j (extractedUnits C W t ht e s).val := by
    rw [extractedUnits_val, extractedUnits_val, inverse_naturality, inverse_naturality]
    rw [localFrame_overlap]
    exact (e.inv.val.app (op (W r ⊓ W s))).hom.map_smul (t r s).val _
  exact congrArg (fun a : SectionRing C (W r ⊓ W s) => a.val ⟨p, hr, hs⟩) he

include ht in
theorem sheafIso_iff_cochain (hcover : ∀ p : C, ∃ r, p ∈ W r) :
    Nonempty (SheafOfModules.unit (sectionRingSheaf C) ≅ moduleSheaf C W t) ↔
      ∃ u : ∀ r, (SectionRing C (W r))ˣ, UnitDescentEquation C W t u := by
  constructor
  · rintro ⟨e⟩
    exact ⟨extractedUnits C W t ht e, extractedUnits_equation C W t ht e⟩
  · rintro ⟨u, hu⟩
    exact ⟨moduleSheafIso C W t hcover u hu⟩

end
end Ueda.OrdinaryGluing.Descent
