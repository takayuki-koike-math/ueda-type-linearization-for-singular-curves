module

public import UedaTypeLinearization.Formal.Unnormalized

/-! Remove zero-jet normalization by an actual open refinement. The
reduced coefficient is locally constant by compact norm rigidity; divide
by that nonzero constant on each refined chart. Overlap constants agree,
so every formal transition equation and all truncation compatibility are
preserved. Connectedness of the whole centre is not required. -/

@[expose] public section
open Set Filter TopologicalSpace CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {X J R : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1)}

namespace UnnormalizedSystem
variable (H : UnnormalizedSystem P R)

theorem exists_constant_neighborhood (hthin : interior P.Z = ∅)
    (hmax : Background.CompactReducedNormRigidity X) (hC : Geometry.ReducedAnalyticCurve P.Z)
    (x : P.Z) : ∃ (i : R) (W : Set X) (c : ℂ), IsOpen W ∧ x.val ∈ W ∧
      W ⊆ H.domain i ∧ c ≠ 0 ∧ ∀ y, y ∈ P.Z ∩ W → H.coefficientFunction i y = c := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp (H.covers x.property)
  have hlc := H.coefficientFunction_locallyConstant hthin hmax hC i
  obtain ⟨W, hW, hpre⟩ := isOpen_induced_iff.mp (hlc.isOpen_fiber (H.coefficientFunction i x))
  have hxW : x.val ∈ W := by
    have hh : (⟨x.val, x.property, hi⟩ : ↥(P.Z ∩ H.domain i)) ∈
        {y : ↥(P.Z ∩ H.domain i) | H.coefficientFunction i y = H.coefficientFunction i x} := rfl
    rw [← hpre] at hh
    exact hh
  refine ⟨i, W ∩ H.domain i, H.coefficientFunction i x, hW.inter (H.isOpen i),
    ⟨hxW, hi⟩, inter_subset_right, H.coefficientFunction_nonzero i x ⟨x.property, hi⟩, ?_⟩
  intro y hy
  have hh : (⟨y, hy.1, hy.2.2⟩ : ↥(P.Z ∩ H.domain i)) ∈
      (Subtype.val : ↥(P.Z ∩ H.domain i) → X) ⁻¹' W := hy.2.1
  rw [hpre] at hh
  exact hh

def normalizedSystem (hthin : interior P.Z = ∅)
    (hmax : Background.CompactReducedNormRigidity X) (hC : Geometry.ReducedAnalyticCurve P.Z) :
    RefinedSystem P ↥P.Z := by
  classical
  choose i W c hW hpW hsub hc hconst using H.exists_constant_neighborhood hthin hmax hC
  let rho (p : P.Z) := H.source (i p)
  have hWV (p : P.Z) : W p ⊆ P.V (rho p) := (hsub p).trans (H.subordinate (i p))
  let inclusion (p : P.Z) : Conormal.centerOpen P.Z (W p) (hW p) ⟶
      Conormal.centerOpen P.Z (H.domain (i p)) (H.isOpen (i p)) :=
    homOfLE (fun x hx => hsub p hx)
  let restrictionUnit (p : P.Z) := Units.map (completionRestriction (E := ℂ × ℂ) P.Z (inclusion p)).toMonoidHom
    (H.coefficient (i p))
  let constUnit (p : P.Z) := functionUnit (E := ℂ × ℂ) P.Z (W p) (hW p) (fun _ => (c p)⁻¹)
    contMDiffOn_const (fun _ _ => inv_ne_zero (hc p))
  let coeff (p : P.Z) := constUnit p * restrictionUnit p
  have jetFormula (r : P.Z) (n : ℕ) (x : Conormal.centerOpen P.Z (W r) (hW r)) :
      unitJetAt (coeff r) n x =
        Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) P.Z (x.val : X) ^ (n + 1))
          (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(x.val : X)} : Set X) ((c r)⁻¹)) *
          unitJetAt (H.coefficient (i r)) n ⟨x.val, hsub r x.property⟩ := rfl
  refine {
    domain := W
    isOpen := hW
    source := rho
    subordinate := hWV
    covers := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hpW ⟨x, hx⟩⟩
    coefficient := coeff
    normalized := ?_
    equation := ?_
  }
  · intro r
    apply zeroJet_eq_of_values
    intro x
    change pointValue P.Z 0 x.val (unitJetAt (coeff r) 0 x) = pointValue P.Z 0 x.val 1
    rw [map_one, jetFormula, map_mul]
    change (c r)⁻¹ * unitPointValue (H.coefficient (i r)) ⟨x.val, hsub r x.property⟩ = 1
    rw [← H.coefficientFunction_on (i r) x.val ⟨x.val.property, hsub r x.property⟩,
      hconst r x.val ⟨x.val.property, x.property⟩, inv_mul_cancel₀ (hc r)]
  · intro n r s p
    let pr : Conormal.centerOpen P.Z (W r) (hW r) := ⟨⟨p.val, p.property.1⟩, p.property.2.1⟩
    let ps : Conormal.centerOpen P.Z (W s) (hW s) := ⟨⟨p.val, p.property.1⟩, p.property.2.2⟩
    let p' : StalkOverlapPoints P.Z H.domain (i r) (i s) :=
      ⟨p.val, p.property.1, hsub r p.property.2.1, hsub s p.property.2.2⟩
    let q := refinedStalkPoint P.Z P.V W rho hWV r s p
    let mk := Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) P.Z (p : X) ^ (n + 1))
    let sg := mk (P.initialScalarGerm (rho r) p q.property.2.1)
    let tg := mk (P.initialScalarGerm (rho s) p q.property.2.2)
    let sigma := mk (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X)
      (P.T (rho r) (rho s) q 0 0))
    let ar := unitJetAt (H.coefficient (i r)) n ⟨pr.val, hsub r pr.property⟩
    let as' := unitJetAt (H.coefficient (i s)) n ⟨ps.val, hsub s ps.property⟩
    let cr := mk (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X) ((c r)⁻¹))
    let cs := mk (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X) ((c s)⁻¹))
    have hcs : c r = c s := (hconst r p ⟨p.property.1, p.property.2.1⟩).symm.trans
      ((H.coefficientFunction_compatible hthin (i r) (i s) p p'.property).trans
        (hconst s p ⟨p.property.1, p.property.2.2⟩))
    have he : ar * sg = sigma * (as' * tg) := H.equation n (i r) (i s) p'
    have hcrcs : cr = cs := congrArg
      (fun z : ℂ => mk (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X) z⁻¹)) hcs
    have hl : unitJetAt (coeff r) n pr * sg = (cr * ar) * sg :=
      congrArg (fun z => z * sg) (jetFormula r n pr)
    have hr : sigma * (unitJetAt (coeff s) n ps * tg) = sigma * ((cs * as') * tg) :=
      congrArg (fun z => sigma * (z * tg)) (jetFormula s n ps)
    apply hl.trans
    apply Eq.trans _ hr.symm
    calc
      (cr * ar) * sg = cr * (ar * sg) := mul_assoc _ _ _
      _ = cr * (sigma * (as' * tg)) := congrArg (fun z => cr * z) he
      _ = sigma * ((cs * as') * tg) := by rw [hcrcs]; ring

include H in
theorem hasNormalizedComparison (hthin : interior P.Z = ∅)
    (hmax : Background.CompactReducedNormRigidity X) (hC : Geometry.ReducedAnalyticCurve P.Z) :
    HasFormalComparison P := ⟨↥P.Z, ⟨H.normalizedSystem hthin hmax hC⟩⟩

end UnnormalizedSystem

theorem unnormalized_iff_normalized (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1))
    (hthin : interior P.Z = ∅) (hmax : Background.CompactReducedNormRigidity X)
    (hC : Geometry.ReducedAnalyticCurve P.Z) :
    HasUnnormalizedComparison P ↔ HasFormalComparison P := by
  constructor
  · rintro ⟨R, ⟨H⟩⟩
    exact H.hasNormalizedComparison hthin hmax hC
  · exact unnormalized_of_normalized P

theorem unnormalized_iff_linearized (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1))
    (hthin : interior P.Z = ∅) (hmax : Background.CompactReducedNormRigidity X)
    (hC : Geometry.ReducedAnalyticCurve P.Z) (hadmissible : ∀ W, P.admissible W)
    (control : Main.SmallDivisorControl P.K P.D) :
    HasUnnormalizedComparison P ↔ Nonempty (Main.LinearizedSystem P) :=
  (unnormalized_iff_normalized P hthin hmax hC).trans (formal_iff_linearized P hthin hadmissible control)

theorem unnormalized_iff_infiniteType (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1))
    (hthin : interior P.Z = ∅) (hmax : Background.CompactReducedNormRigidity X)
    (hC : Geometry.ReducedAnalyticCurve P.Z) (hadmissible : ∀ W, P.admissible W)
    (control : Main.SmallDivisorControl P.K P.D) :
    HasUnnormalizedComparison P ↔ P.InfiniteType :=
  (unnormalized_iff_normalized P hthin hmax hC).trans (formal_iff_infiniteType P hthin hadmissible control)

end
end Ueda.Formal
