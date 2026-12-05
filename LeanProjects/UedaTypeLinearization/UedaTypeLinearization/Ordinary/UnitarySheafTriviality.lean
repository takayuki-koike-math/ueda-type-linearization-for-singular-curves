module

public import UedaTypeLinearization.Ordinary.OrdinaryPicardClasses

/-! An actual trivialization of a unitary module sheaf gives holomorphic
unit coefficients, hence an actual LC unitary gauge on a compact curve. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Conormal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option Elab.async false
variable {X Λ : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  {C : Set X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {M : SheafOfModules.{0} (scalarRingSheaf (E := ℂ × ℂ) C)}

theorem pointValue_constant (p : C) (a : ℂ) :
    pointValue C p (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (p : X))
      (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X) a)) = a := by
  rfl

theorem center_region_eq (V : Set X) (hV : IsOpen V) :
    ambientCenterRegion C (centerOpen C V hV) = C ∩ V := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨p.property, hp⟩
  · rintro ⟨hx, hv⟩; exact ⟨⟨x, hx⟩, hv, rfl⟩

namespace UnitarySheafPresentation
variable (T : UnitarySheafPresentation C V hV M)
  (e : M ≅ SheafOfModules.unit (scalarRingSheaf (E := ℂ × ℂ) C))

def trivializingUnit (a : Λ) : (ScalarSection (E := ℂ × ℂ) C (centerOpen C (V a) (hV a)))ˣ :=
  Formal.rankOneUnit ((T.transport e).basis.equiv a _ le_rfl)

def trivializingCoefficient (a : Λ) : X → ℂ :=
  scalarFunction C (centerOpen C (V a) (hV a)) (T.trivializingUnit e a).val

theorem coefficient_holomorphic (a : Λ) :
    LocallyHolomorphicOnSubset 𝓘(ℂ, ℂ × ℂ) (C ∩ V a) (T.trivializingCoefficient e a) := by
  have h := scalarFunction_holomorphic C (centerOpen C (V a) (hV a)) (T.trivializingUnit e a).val
  rw [center_region_eq] at h
  exact h

theorem coefficient_nonzero (a : Λ) (x : X) (hx : x ∈ C ∩ V a) :
    T.trivializingCoefficient e a x ≠ 0 := by
  let p : centerOpen C (V a) (hV a) := ⟨⟨x, hx.1⟩, hx.2⟩
  let f := (pointValue (E := ℂ × ℂ) C p.val).comp (scalarEvaluation (E := ℂ × ℂ) C _ p)
  have hn : f (T.trivializingUnit e a).val ≠ 0 :=
    (Units.map f.toMonoidHom (T.trivializingUnit e a)).ne_zero
  intro hz
  exact hn ((scalarFunction_at (E := ℂ × ℂ) C _ (T.trivializingUnit e a).val p).symm.trans hz)

theorem coefficient_equation (a b : Λ) (x : X) (ha : x ∈ C ∩ V a) (hb : x ∈ C ∩ V b) :
    T.trivializingCoefficient e a x =
      (T.transition.val a b ⟨⟨x, ha.1⟩, ha.2, hb.2⟩ : ℂ) * T.trivializingCoefficient e b x := by
  let G := T.transport e
  let Wa := centerOpen C (V a) (hV a)
  let Wb := centerOpen C (V b) (hV b)
  let O := Wa ⊓ Wb
  let p : O := ⟨⟨x, ha.1⟩, ha.2, hb.2⟩
  let ia : O ⟶ Wa := homOfLE inf_le_left
  let ib : O ⟶ Wb := homOfLE inf_le_right
  obtain ⟨c, hc, ht⟩ := G.change a b
  have ht' : scalarRestriction C ia (T.trivializingUnit e a).val =
      c * scalarRestriction C ib (T.trivializingUnit e b).val := ht
  have hp : pointValue C p.val (c.val p) = T.transition.toComplex _ a b p.val :=
    (congrArg (pointValue C p.val) (hc p)).trans (pointValue_constant p.val _)
  have he := congrArg (fun s : ScalarSection (E := ℂ × ℂ) C O => pointValue C p.val (s.val p)) ht'
  change pointValue C p.val ((T.trivializingUnit e a).val.val ⟨p.val, ha.2⟩) =
    pointValue C p.val (c.val p * (T.trivializingUnit e b).val.val ⟨p.val, hb.2⟩) at he
  rw [map_mul, hp, T.transition.toComplex_on _ a b p.val ha.2 hb.2] at he
  exact (scalarFunction_at C Wa _ ⟨p.val, ha.2⟩).trans
    (he.trans (congrArg ((T.transition.val a b p : ℂ) * ·)
      (scalarFunction_at C Wb _ ⟨p.val, hb.2⟩).symm))

def holomorphicTrivialization : Flat.HolomorphicTrivialization C V T.transition where
  coefficient := T.trivializingCoefficient e
  holomorphic := T.coefficient_holomorphic e
  nonzero := T.coefficient_nonzero e
  equation := T.coefficient_equation e

include e in
theorem flat_class_eq_one_of_sheaf_iso
    (hmax : Background.CompactReducedNormRigidity X)
    (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C) :
    Flat.classOf _ T.transition = 1 :=
  (T.holomorphicTrivialization e).class_eq_one hmax hC hcompact hV T.covers

end UnitarySheafPresentation
end
end Ueda.Conormal
