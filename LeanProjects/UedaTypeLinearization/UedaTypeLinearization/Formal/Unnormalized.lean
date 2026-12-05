module

public import UedaTypeLinearization.Formal.PrincipalCancellation
public import UedaTypeLinearization.Formal.ZeroJet

/-! Formal frame comparisons without prescribed zero-jet normalization.
The reduced coefficient values agree on overlaps, by cancellation modulo
I^2 using the original conormal transition, and compact norm rigidity
therefore makes them locally constant along the reduced centre. -/

@[expose] public section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {X J R : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1))

structure UnnormalizedSystem (R : Type) where
  domain : R → Set X
  isOpen : ∀ r, IsOpen (domain r)
  source : R → J
  subordinate : ∀ r, domain r ⊆ P.V (source r)
  covers : P.Z ⊆ ⋃ r, domain r
  coefficient : ∀ r, (Completion (E := ℂ × ℂ) P.Z
    (Conormal.centerOpen P.Z (domain r) (isOpen r)))ˣ
  equation : TransitionEquations P domain isOpen source subordinate coefficient

def HasUnnormalizedComparison : Prop := ∃ R : Type, Nonempty (UnnormalizedSystem P R)

def RefinedSystem.forgetNormalization {P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1)}
    (H : RefinedSystem P R) : UnnormalizedSystem P R where
  domain := H.domain
  isOpen := H.isOpen
  source := H.source
  subordinate := H.subordinate
  covers := H.covers
  coefficient := H.coefficient
  equation := H.equation

theorem unnormalized_of_normalized (H : HasFormalComparison P) : HasUnnormalizedComparison P := by
  obtain ⟨R, ⟨H⟩⟩ := H
  exact ⟨R, ⟨H.forgetNormalization⟩⟩

namespace UnnormalizedSystem
variable {P} (H : UnnormalizedSystem P R)

theorem reducedValues_compatible (hthin : interior P.Z = ∅)
    (r s : R) (p : StalkOverlapPoints P.Z H.domain r s) :
    unitPointValue (H.coefficient r) ⟨⟨p.val, p.property.1⟩, p.property.2.1⟩ =
      unitPointValue (H.coefficient s) ⟨⟨p.val, p.property.1⟩, p.property.2.2⟩ := by
  let pr : Conormal.centerOpen P.Z (H.domain r) (H.isOpen r) :=
    ⟨⟨p.val, p.property.1⟩, p.property.2.1⟩
  let ps : Conormal.centerOpen P.Z (H.domain s) (H.isOpen s) :=
    ⟨⟨p.val, p.property.1⟩, p.property.2.2⟩
  let q := refinedStalkPoint P.Z P.V H.domain H.source H.subordinate r s p
  let I := centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) P.Z (p : X)
  let sg := P.initialScalarGerm (H.source r) p q.property.2.1
  let tg := P.initialScalarGerm (H.source s) p q.property.2.2
  let sigma := holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X)
    (P.T (H.source r) (H.source s) q 0 0)
  let mk := Ideal.Quotient.mk (I ^ 2)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (unitJetAt (H.coefficient r) 1 pr)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (unitJetAt (H.coefficient s) 1 ps)
  have hl := congrArg (fun z : PointRing (E := ℂ × ℂ) P.Z 1 pr.val => z * mk sg) ha
  have hr := congrArg (fun z : PointRing (E := ℂ × ℂ) P.Z 1 ps.val => mk sigma * (z * mk tg)) hb
  have he := hl.trans ((H.equation 1 r s p).trans hr.symm)
  have hformal : a * sg - sigma * (b * tg) ∈ I ^ 2 := by
    apply Ideal.Quotient.eq.mp
    exact (map_mul mk a sg).trans (he.trans ((map_mul mk sigma (b * tg)).trans
      (congrArg (fun z => mk sigma * z) (map_mul mk b tg))).symm)
  have hgen : Ideal.span {tg} = I :=
    P.scalarDefiningCover.generates (H.source s) p ⟨p.property.1, q.property.2.2⟩
  have hc : Function.Injective (fun z : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X) => z * tg) :=
    Main.scalarPointGerm_mul_injective_of_empty_interior P.Z (P.V (H.source s)) hthin
      (P.hV (H.source s)) (P.scalarDefiningCover.coord (H.source s))
      (P.scalarDefiningCover.holomorphic (H.source s))
      (fun x hx hxZ hz => hxZ ((P.scalarDefiningCover.zero_iff (H.source s) x hx).mp hz))
      p q.property.2.2
  have hsig0 : P.T (H.source r) (H.source s) q 0 0 ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [← P.hTunit (H.source r) (H.source s) q,
      Main.unitary_scalar_norm_one (P.Tunit (H.source r) (H.source s) q)]
    exact one_ne_zero
  have hsig : IsUnit sigma := (isUnit_iff_ne_zero.mpr hsig0).map
    (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X))
  have hred := comparison_reduced_coefficients_equal I sg tg a b sigma hgen hc hsig
    (P.initialScalar_firstOrder (H.source r) (H.source s) q) hformal
  have hv := congrArg (Conormal.pointValue (E := ℂ × ℂ) P.Z pr.val) hred
  have hav : holomorphicValue 𝓘(ℂ, ℂ × ℂ) (p : X) (by simp [pr]) a =
      unitPointValue (H.coefficient r) pr :=
    (congrArg (pointValue (E := ℂ × ℂ) P.Z 1 pr.val) ha).trans
      (unitPointValue_at_order (H.coefficient r) 1 pr)
  have hbv : holomorphicValue 𝓘(ℂ, ℂ × ℂ) (p : X) (by simp [ps]) b =
      unitPointValue (H.coefficient s) ps :=
    (congrArg (pointValue (E := ℂ × ℂ) P.Z 1 ps.val) hb).trans
      (unitPointValue_at_order (H.coefficient s) 1 ps)
  exact hav.symm.trans (hv.trans hbv)

def coefficientFunction (r : R) : X → ℂ :=
  sectionFunction P.Z 0 (Conormal.centerOpen P.Z (H.domain r) (H.isOpen r))
    (project P.Z _ 0 (H.coefficient r).val)

theorem coefficientFunction_on (r : R) (x : X) (hx : x ∈ P.Z ∩ H.domain r) :
    H.coefficientFunction r x = unitPointValue (H.coefficient r) ⟨⟨x, hx.1⟩, hx.2⟩ :=
  sectionFunction_at P.Z 0 _ _ ⟨⟨x, hx.1⟩, hx.2⟩

theorem coefficientFunction_nonzero (r : R) (x : X) (hx : x ∈ P.Z ∩ H.domain r) :
    H.coefficientFunction r x ≠ 0 := by
  rw [H.coefficientFunction_on r x hx]
  exact unitPointValue_ne_zero _ _

theorem coefficientFunction_holomorphic (r : R) :
    LocallyHolomorphicOnSubset 𝓘(ℂ, ℂ × ℂ) (P.Z ∩ H.domain r) (H.coefficientFunction r) := by
  intro x hx
  obtain ⟨A⟩ := (project P.Z _ 0 (H.coefficient r).val).exists_nearRepresentative ⟨⟨x, hx.1⟩, hx.2⟩
  refine ⟨A.domain, A.isOpen, A.point_mem, A.func, A.holomorphic, ?_⟩
  intro y hy
  exact (A.function_eq y ⟨hy.1.1, hy.2⟩).symm

theorem coefficientFunction_compatible (hthin : interior P.Z = ∅)
    (r s : R) (x : X) (hx : x ∈ P.Z ∩ (H.domain r ∩ H.domain s)) :
    H.coefficientFunction r x = H.coefficientFunction s x := by
  rw [H.coefficientFunction_on r x ⟨hx.1, hx.2.1⟩,
    H.coefficientFunction_on s x ⟨hx.1, hx.2.2⟩]
  exact H.reducedValues_compatible hthin r s ⟨x, hx⟩

theorem coefficientFunction_locallyConstant (hthin : interior P.Z = ∅)
    (hmax : Background.CompactReducedNormRigidity X) (hC : Geometry.ReducedAnalyticCurve P.Z) :
    ∀ r, IsLocallyConstant (fun x : ↥(P.Z ∩ H.domain r) => H.coefficientFunction r x) := by
  apply hmax P.Z hC P.hZ R H.domain H.isOpen H.covers H.coefficientFunction H.coefficientFunction_holomorphic
  intro r s x hx hy
  exact congrArg norm (H.coefficientFunction_compatible hthin r s x ⟨hx.1, hx.2, hy.2⟩)

end UnnormalizedSystem
end
end Ueda.Formal
