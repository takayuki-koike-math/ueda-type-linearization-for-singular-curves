module

public import UedaTypeLinearization.Formal.GaugeIsomorphisms

/-! A module-sheaf isomorphism between two unit-cocycle models determines its unit gauge. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Formal.Descent
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {E X R : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  (C : Set X) (W : R → Opens C)
  (a b : ∀ r s, (SectionRing (E := E) C (W r ⊓ W s))ˣ)
  (ha : CocycleLaw C W a) (hb : CocycleLaw C W b)

include hb in
theorem cocycle_diagonal (r : R) (p : W r) (n : ℕ) :
    unitJetAt (E := E) (b r r) n ⟨p.val, p.property, p.property⟩ = 1 := by
  have h := hb r r r p.val p.property p.property p.property n
  have hi := jet_inv_val (E := E) C (b r r) n ⟨p.val, p.property, p.property⟩
  have hh := congrArg (unitJetAt (E := E) ((b r r)⁻¹) n ⟨p.val, p.property, p.property⟩ * ·) h
  simpa only [← mul_assoc, hi, one_mul] using hh

variable (e : moduleSheaf C W a ≅ moduleSheaf C W b)

def gaugeComponentEquiv (U : Opens C) : Sections C W a U ≃ₗ[SectionRing (E := E) C U] Sections C W b U :=
  ((SheafOfModules.evaluation (R := sectionRingSheaf (E := E) C) (op U)).mapIso e).toLinearEquiv

def gaugeUnits (r : R) : (SectionRing (E := E) C (W r))ˣ :=
  rankOneUnit (((localEquiv C W a ha r).trans (gaugeComponentEquiv C W a b e (W r))).trans
    (localEquiv C W b hb r).symm)

theorem gaugeUnits_frame (r : R) :
    (e.hom.val.app (op (W r))) (localFrame C W a ha r) =
      (gaugeUnits C W a b ha hb e r).val • localFrame C W b hb r := by
  change (gaugeComponentEquiv C W a b e (W r)) (localEquiv C W a ha r 1) =
    (gaugeUnits C W a b ha hb e r).val • (localEquiv C W b hb r 1)
  rw [← (localEquiv C W b hb r).map_smul, smul_eq_mul, mul_one]
  exact ((localEquiv C W b hb r).apply_symm_apply _).symm

theorem gaugeUnits_coefficient (r k : R) :
    ((e.hom.val.app (op (W r))) (localFrame C W a ha r)).val k =
      sectionRingRestriction (E := E) C (homOfLE (show W r ⊓ W k ≤ W r from inf_le_left))
        (gaugeUnits C W a b ha hb e r).val * (b r k).val := by
  rw [gaugeUnits_frame]
  change _ * (localFrame C W b hb r).val k = _
  rw [localFrame_coefficient]

theorem gaugeUnits_equation : GaugeEquation C W a b (gaugeUnits C W a b ha hb e) := by
  intro r s p hr hs n
  let i : W r ⊓ W s ⟶ W r := homOfLE inf_le_left
  let j : W r ⊓ W s ⟶ W s := homOfLE inf_le_right
  have he : restrict C W b i ((e.hom.val.app (op (W r))) (localFrame C W a ha r)) =
      (a r s).val • restrict C W b j ((e.hom.val.app (op (W s))) (localFrame C W a ha s)) := by
    have hi : (e.hom.val.app (op (W r ⊓ W s))) (restrict C W a i (localFrame C W a ha r)) =
        restrict C W b i ((e.hom.val.app (op (W r))) (localFrame C W a ha r)) :=
      PresheafOfModules.naturality_apply e.hom.val i.op (localFrame C W a ha r)
    have hj : (e.hom.val.app (op (W r ⊓ W s))) (restrict C W a j (localFrame C W a ha s)) =
        restrict C W b j ((e.hom.val.app (op (W s))) (localFrame C W a ha s)) :=
      PresheafOfModules.naturality_apply e.hom.val j.op (localFrame C W a ha s)
    exact hi.symm.trans ((congrArg (e.hom.val.app (op (W r ⊓ W s)))
      (localFrame_overlap C W a ha r s)).trans
      (((e.hom.val.app (op (W r ⊓ W s))).hom.map_smul (a r s).val _).trans
        (congrArg ((a r s).val • ·) hj)))
  have hp := congrArg (fun f : Sections C W b (W r ⊓ W s) =>
    ((f.val s).val n).val ⟨p, ⟨hr, hs⟩, hs⟩) he
  change ((((e.hom.val.app (op (W r))) (localFrame C W a ha r)).val s).val n).val ⟨p, hr, hs⟩ =
    unitJetAt (E := E) (a r s) n ⟨p, hr, hs⟩ *
      ((((e.hom.val.app (op (W s))) (localFrame C W a ha s)).val s).val n).val ⟨p, hs, hs⟩ at hp
  rw [gaugeUnits_coefficient, gaugeUnits_coefficient] at hp
  change unitJetAt (E := E) (gaugeUnits C W a b ha hb e r) n ⟨p, hr⟩ *
      unitJetAt (E := E) (b r s) n ⟨p, hr, hs⟩ =
    unitJetAt (E := E) (a r s) n ⟨p, hr, hs⟩ *
      (unitJetAt (E := E) (gaugeUnits C W a b ha hb e s) n ⟨p, hs⟩ *
        unitJetAt (E := E) (b s s) n ⟨p, hs, hs⟩) at hp
  rw [cocycle_diagonal C W b hb s ⟨p, hs⟩ n, mul_one] at hp
  exact (mul_comm _ _).trans (hp.trans (mul_comm _ _))

include ha hb in
theorem sheafIso_iff_gauge : Nonempty (moduleSheaf C W a ≅ moduleSheaf C W b) ↔
    ∃ u : ∀ r, (SectionRing (E := E) C (W r))ˣ, GaugeEquation C W a b u := by
  constructor
  · rintro ⟨e⟩; exact ⟨gaugeUnits C W a b ha hb e, gaugeUnits_equation C W a b ha hb e⟩
  · rintro ⟨u, hu⟩; exact ⟨gaugeSheafIso C W a b u hu⟩

end
end Ueda.Formal.Descent
