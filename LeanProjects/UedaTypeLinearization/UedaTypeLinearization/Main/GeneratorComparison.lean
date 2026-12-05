module

public import UedaTypeLinearization.Main.RootAtlasBridge
public import UedaTypeLinearization.Main.ConormalAlgebra

/-!
# Actual unit comparisons on a finite common refinement

Status: UNCOMPILED proof scripts; not a completed flat comparison theorem.

Two ordinary scalar defining covers are compared by holomorphic units on
an explicitly constructed finite common refinement. The unit ratios are
OUTPUTS of the point-ideal argument, not additional hypotheses. Their
centre quotient classes are units and measure exactly the discrepancy
of the first-order frames. Regularity of a defining germ is proved from
continuity and the empty interior of the centre.

This constructs local comparison data. It does NOT prove those quotient
classes are locally constant, build the global Hom sheaf, invoke the
compact-flat parallel-section theorem, or identify RootAtlas with
LinearizedSystem P. None of those missing conclusions is assumed here.
-/

open scoped Topology Manifold ContDiff BigOperators
open Set Filter
namespace Ueda.Main
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {E X J K : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {Z Ω Ψ : Set X}

/-- Multiplication by the germ of a defining function is injective in the
ACTUAL ambient holomorphic point ring. No division at a zero and no
integral-domain axiom on the centre is used. -/
public theorem scalarPointGerm_mul_injective_of_empty_interior
    (Z V : Set X) (hthin : interior Z = ∅) (hV : IsOpen V)
    (s : X → ℂ) (hs : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ s V)
    (hsne : ∀ x ∈ V, x ∉ Z → s x ≠ 0) (p : X) (hp : p ∈ V) :
    Function.Injective (fun a : HolomorphicAlong 𝓘(ℂ, E) ({p} : Set X) =>
      a * scalarPointGerm V hV s hs p hp) := by
  intro a b hab
  obtain ⟨f, hf, hfh⟩ := a.property
  obtain ⟨g, hg, hgh⟩ := b.property
  have hfh' : ∀ᶠ x in 𝓝 p, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ f x := by
    simpa only [nhdsSet_singleton] using hfh
  have hgh' : ∀ᶠ x in 𝓝 p, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ g x := by
    simpa only [nhdsSet_singleton] using hgh
  have heq : ∀ᶠ x in 𝓝 p, f x * s x = g x * s x := by
    have hv := congrArg Subtype.val hab
    change a.val * (s : Germ (𝓝ˢ ({p} : Set X)) ℂ) =
      b.val * (s : Germ (𝓝ˢ ({p} : Set X)) ℂ) at hv
    rw [← hf, ← hg] at hv
    change ((fun x => f x * s x) : Germ (𝓝ˢ ({p} : Set X)) ℂ) =
      ((fun x => g x * s x) : Germ (𝓝ˢ ({p} : Set X)) ℂ) at hv
    simpa only [nhdsSet_singleton, Filter.EventuallyEq] using (Germ.coe_eq.mp hv)
  have hN : ∀ᶠ x in 𝓝 p, x ∈ V ∧
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ f x ∧
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ g x ∧ f x * s x = g x * s x := by
    filter_upwards [hV.mem_nhds hp, hfh', hgh', heq] with x hx hfx hgx heqx
    exact ⟨hx, hfx, hgx, heqx⟩
  obtain ⟨W, hWsub, hW, hpW⟩ := mem_nhds_iff.mp hN
  have hfg : EqOn f g W := continuousOn_mul_cancel_off_empty_interior
    Z W hthin hW f g s
    (fun x hx => (hWsub hx).2.1.continuousAt.continuousWithinAt)
    (fun x hx => (hWsub hx).2.2.1.continuousAt.continuousWithinAt)
    (fun x hx hxZ => hsne x (hWsub hx).1 hxZ)
    (fun x hx => (hWsub hx).2.2.2)
  apply Subtype.ext
  rw [← hf, ← hg]
  apply Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  filter_upwards [hW.mem_nhds hpW] with x hx
  exact hfg hx

/-- A finite common refinement with honest holomorphic unit comparisons.
Finiteness of A is supplied by the existence theorem, not assumed in this
record. This record is an OUTPUT; it is never postulated by the endpoint. -/
public structure CommonUnitRefinement
    (C : ScalarDefiningCover E X J Z Ω)
    (D : ScalarDefiningCover E X K Z Ψ) (A : Type) where
  source : A → J
  target : A → K
  domain : A → Set X
  isOpen : ∀ i, IsOpen (domain i)
  in_source : ∀ i, domain i ⊆ C.domain (source i)
  in_target : ∀ i, domain i ⊆ D.domain (target i)
  covers : Z ⊆ ⋃ i, domain i
  coefficient : A → X → ℂ
  holomorphic : ∀ i, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (coefficient i) (domain i)
  nonzero : ∀ i x, x ∈ domain i → coefficient i x ≠ 0
  equation : ∀ i x, x ∈ domain i →
    D.coord (target i) x = coefficient i x * C.coord (source i) x

/-- Compactness and equality of the actual centre point ideals produce
a finite common refinement and its holomorphic unit ratios. Flatness,
root data and parallel-section assertions are NOT needed for this step. -/
public theorem ScalarDefiningCover.exists_finite_commonUnitRefinement
    (C : ScalarDefiningCover E X J Z Ω)
    (D : ScalarDefiningCover E X K Z Ψ) (hcompact : IsCompact Z) :
    ∃ t : Finset Z, Nonempty (CommonUnitRefinement C D (↥t)) := by
  classical
  have hlocal : ∀ p : Z, ∃ (j : J) (k : K) (W : Set X) (a : X → ℂ),
      IsOpen W ∧ (p : X) ∈ W ∧ W ⊆ C.domain j ∧ W ⊆ D.domain k ∧
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ a W ∧
      (∀ x ∈ W, a x ≠ 0) ∧
      (∀ x ∈ W, D.coord k x = a x * C.coord j x) := by
    intro p
    obtain ⟨j, hpj⟩ := mem_iUnion.mp (C.covers p.property)
    obtain ⟨k, hpk⟩ := mem_iUnion.mp (D.covers p.property)
    let U := C.domain j ∩ D.domain k
    have hU : IsOpen U := (C.isOpen j).inter (D.isOpen k)
    have hpU : (p : X) ∈ U := ⟨hpj, hpk⟩
    have hC : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (C.coord j) U :=
      (C.holomorphic j).mono inter_subset_left
    have hD : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (D.coord k) U :=
      (D.holomorphic k).mono inter_subset_right
    have hpoint : Ideal.span {scalarPointGerm U hU (D.coord k) hD p hpU} =
        Ideal.span {scalarPointGerm U hU (C.coord j) hC p hpU} := by
      calc
        Ideal.span {scalarPointGerm U hU (D.coord k) hD p hpU} =
            Ideal.span {(scalarPointGerm (D.domain k) (D.isOpen k)
              (D.coord k) (D.holomorphic k) p hpk)} :=
          congrArg (fun z => Ideal.span ({z} : Set (HolomorphicAlong 𝓘(ℂ, E) ({(p : X)} : Set X))))
            (scalarPointGerm_restrict (D.domain k) U (D.isOpen k) hU inter_subset_right
              (D.coord k) (D.holomorphic k) p hpU)
        _ = centerStalkIdeal 𝓘(ℂ, E) Z p := D.generates k p ⟨p.property, hpk⟩
        _ = Ideal.span {(scalarPointGerm (C.domain j) (C.isOpen j)
              (C.coord j) (C.holomorphic j) p hpj)} :=
          (C.generates j p ⟨p.property, hpj⟩).symm
        _ = Ideal.span {scalarPointGerm U hU (C.coord j) hC p hpU} :=
          congrArg (fun z => Ideal.span ({z} : Set (HolomorphicAlong 𝓘(ℂ, E) ({(p : X)} : Set X))))
            (scalarPointGerm_restrict (C.domain j) U (C.isOpen j) hU inter_subset_left
              (C.coord j) (C.holomorphic j) p hpU).symm
    obtain ⟨W, a, hW, hpW, hWU, ha, hane, heq⟩ :=
      exists_local_unit_factor_of_pointIdeal_eq (D.coord k) (C.coord j)
        U hU hD hC p hpU hpoint
    exact ⟨j, k, W, a, hW, hpW, hWU.trans inter_subset_left,
      hWU.trans inter_subset_right, ha, hane, heq⟩
  choose j k W a hW hpW hWC hWD ha hne heq using hlocal
  have hcover : Z ⊆ ⋃ p : Z, W p := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, hpW ⟨p, hp⟩⟩
  obtain ⟨t, ht⟩ := hcompact.elim_finite_subcover W hW hcover
  refine ⟨t, ⟨{
    source := fun i => j i.val
    target := fun i => k i.val
    domain := fun i => W i.val
    isOpen := fun i => hW i.val
    in_source := fun i => hWC i.val
    in_target := fun i => hWD i.val
    covers := ?_
    coefficient := fun i => a i.val
    holomorphic := fun i => ha i.val
    nonzero := fun i => hne i.val
    equation := fun i => heq i.val
  }⟩⟩
  intro p hp
  obtain ⟨q, hqt, hpq⟩ := mem_iUnion₂.mp (ht hp)
  exact mem_iUnion.mpr ⟨⟨q, hqt⟩, hpq⟩

namespace CommonUnitRefinement

variable {C : ScalarDefiningCover E X J Z Ω}
  {D : ScalarDefiningCover E X K Z Ψ} {A : Type}
  (L : CommonUnitRefinement C D A)

@[expose] public def sourceGerm (i : A) (p : X) (hp : p ∈ L.domain i) :
    HolomorphicAlong 𝓘(ℂ, E) ({p} : Set X) :=
  scalarPointGerm (L.domain i) (L.isOpen i) (C.coord (L.source i))
    ((C.holomorphic (L.source i)).mono (L.in_source i)) p hp

@[expose] public def targetGerm (i : A) (p : X) (hp : p ∈ L.domain i) :
    HolomorphicAlong 𝓘(ℂ, E) ({p} : Set X) :=
  scalarPointGerm (L.domain i) (L.isOpen i) (D.coord (L.target i))
    ((D.holomorphic (L.target i)).mono (L.in_target i)) p hp

@[expose] public def coefficientGerm (i : A) (p : X) (hp : p ∈ L.domain i) :
    HolomorphicAlong 𝓘(ℂ, E) ({p} : Set X) :=
  scalarPointGerm (L.domain i) (L.isOpen i) (L.coefficient i) (L.holomorphic i) p hp

public theorem targetGerm_eq (i : A) (p : X) (hp : p ∈ L.domain i) :
    L.targetGerm i p hp = L.coefficientGerm i p hp * L.sourceGerm i p hp := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  change ∀ᶠ x in 𝓝ˢ ({p} : Set X),
    D.coord (L.target i) x = L.coefficient i x * C.coord (L.source i) x
  rw [nhdsSet_singleton]
  filter_upwards [(L.isOpen i).mem_nhds hp] with x hx
  exact L.equation i x hx

public theorem sourceGerm_generates (i : A) (p : X) (hp : p ∈ Z ∩ L.domain i) :
    Ideal.span {L.sourceGerm i p hp.2} = centerStalkIdeal 𝓘(ℂ, E) Z p := by
  have heq := scalarPointGerm_restrict (C.domain (L.source i)) (L.domain i)
    (C.isOpen (L.source i)) (L.isOpen i) (L.in_source i)
    (C.coord (L.source i)) (C.holomorphic (L.source i)) p hp.2
  change Ideal.span {(scalarPointGerm (L.domain i) (L.isOpen i) (C.coord (L.source i))
    ((C.holomorphic (L.source i)).mono (L.in_source i)) p hp.2)} = _
  rw [heq]
  exact C.generates (L.source i) p ⟨hp.1, L.in_source i hp.2⟩

public theorem coefficientGerm_isUnit (i : A) (p : X) (hp : p ∈ L.domain i) :
    IsUnit (L.coefficientGerm i p hp) := by
  apply isUnit_holomorphicAlong_of_value_ne_zero 𝓘(ℂ, E) p
  exact L.nonzero i p hp

/-- An actual unit in O_{X,p}/I_{Z,p}, not just a nonzero value in C. -/
public theorem quotient_coefficient_isUnit (i : A) (p : X) (hp : p ∈ L.domain i) :
    IsUnit (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, E) Z p)
      (L.coefficientGerm i p hp)) :=
  (L.coefficientGerm_isUnit i p hp).map
    (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, E) Z p))

/-- First-order normalization is exactly the identity of the comparison
coefficient in the local ring of the centre. This theorem does not claim
that the constructed coefficient already has that identity. -/
public theorem firstOrder_iff_quotient_coefficient_eq_one
    (hthin : interior Z = ∅) (i : A) (p : X) (hp : p ∈ Z ∩ L.domain i) :
    L.targetGerm i p hp.2 - L.sourceGerm i p hp.2 ∈
        centerStalkIdeal 𝓘(ℂ, E) Z p ^ 2 ↔
      Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, E) Z p)
        (L.coefficientGerm i p hp.2) = 1 := by
  have hc : Function.Injective (fun b : HolomorphicAlong 𝓘(ℂ, E) ({p} : Set X) =>
      b * L.sourceGerm i p hp.2) :=
    scalarPointGerm_mul_injective_of_empty_interior Z (L.domain i) hthin (L.isOpen i)
      (C.coord (L.source i)) ((C.holomorphic (L.source i)).mono (L.in_source i))
      (fun x hx hxZ h => hxZ ((C.zero_iff (L.source i) x (L.in_source i hx)).mp h)) p hp.2
  rw [L.targetGerm_eq i p hp.2]
  exact unit_multiple_firstOrder_iff_quotient_eq_one
    (centerStalkIdeal 𝓘(ℂ, E) Z p) (L.sourceGerm i p hp.2)
    (L.coefficientGerm i p hp.2) (L.sourceGerm_generates i p hp) hc

/-- The common refinement induces the expected source-overlap point. -/
@[expose] public def sourceOverlapPoint (i k : A)
    (p : StalkOverlapPoints Z L.domain i k) :
    StalkOverlapPoints Z C.domain (L.source i) (L.source k) :=
  ⟨p.val, p.property.1, L.in_source i p.property.2.1,
    L.in_source k p.property.2.2⟩

end CommonUnitRefinement

section Prepared

variable [CompleteSpace E] [T2Space X] [Fintype J]

/-- The scalar initial point germ, without a new geometric input. -/
@[expose] public def PreparedCover.initialScalarGerm
    (P : PreparedCover E X J (Fin 1)) (j : J) (p : X) (hp : p ∈ P.V j) :
    HolomorphicAlong 𝓘(ℂ, E) ({p} : Set X) :=
  scalarPointGerm (P.V j) (P.hV j) (fun x => P.s j x 0)
    ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).contMDiff.comp_contMDiffOn (P.hs j)) p hp

/-- Extract the scalar first-order transition from the EXISTING P.hts
field. This order condition is not added again as a new hypothesis. -/
public theorem PreparedCover.initialScalar_firstOrder
    (P : PreparedCover E X J (Fin 1)) (j k : J)
    (p : StalkOverlapPoints P.Z P.V j k) :
    P.initialScalarGerm j p p.property.2.1 -
      holomorphicConstant 𝓘(ℂ, E) ({(p : X)} : Set X) (P.T j k p 0 0) *
        P.initialScalarGerm k p p.property.2.2 ∈
      centerStalkIdeal 𝓘(ℂ, E) P.Z (p : X) ^ 2 := by
  have hpow := overlap_pow_at_point (I := 𝓘(ℂ, E)) P.V P.hV P.T j k 2
    (Discrepancy (fixedSectionStalkCover 𝓘(ℂ, E) P.Z P.V P.hV P.T)
      (sectionPolynomialSystem P.Z P.V P.hV P.T P.s P.hs) j k 0)
    (P.hts j k 0) p
  have hr (a : J) (ha : (p : X) ∈ P.V a) :
      sectionPointRestriction 𝓘(ℂ, E) (P.V a) (p : X) ha
        (sectionPolynomialSystem P.Z P.V P.hV P.T P.s P.hs a 0) =
      P.initialScalarGerm a p ha := by
    apply Subtype.ext
    change restrictFunctionGerm _
      ((fun x => normalEuclideanBasis.repr (P.s a x) (0 : Fin 1)) :
        Germ (𝓝ˢ (P.V a)) ℂ) =
      ((fun x => P.s a x 0) : Germ (𝓝ˢ ({(p : X)} : Set X)) ℂ)
    simp only [restrictFunctionGerm_ofFun, normalEuclideanBasis_repr]
  have hd : Discrepancy (fixedSectionStalkCover 𝓘(ℂ, E) P.Z P.V P.hV P.T)
      (sectionPolynomialSystem P.Z P.V P.hV P.T P.s P.hs) j k 0 p =
        holomorphicConstant 𝓘(ℂ, E) ({(p : X)} : Set X) (P.T j k p 0 0) *
          P.initialScalarGerm k p p.property.2.2 -
        P.initialScalarGerm j p p.property.2.1 := by
    simp only [Discrepancy, Matrix.mulVec_apply_eq_sum, Pi.sub_apply,
      Finset.sum_apply, Pi.mul_apply]
    change (∑ l : Fin 1,
      holomorphicConstant 𝓘(ℂ, E) ({(p : X)} : Set X) (P.T j k p 0 l) *
        sectionPointRestriction 𝓘(ℂ, E) (P.V k) (p : X) p.property.2.2
          (sectionPolynomialSystem P.Z P.V P.hV P.T P.s P.hs k l)) -
      sectionPointRestriction 𝓘(ℂ, E) (P.V j) (p : X) p.property.2.1
        (sectionPolynomialSystem P.Z P.V P.hV P.T P.s P.hs j 0) = _
    simp only [Fin.sum_univ_one, hr]
  rw [hd] at hpow
  simpa only [neg_sub] using
    (centerStalkIdeal 𝓘(ℂ, E) P.Z (p : X) ^ 2).neg_mem hpow

/-- On the common refinement, the actual unit comparison coefficients
satisfy the Hom transition equation in O_{X,p}/I_{Z,p}, between the
prescribed P transitions and the transitions induced by the root atlas.

This is compatibility of local holomorphic comparison data, NOT a proof
of their local constancy and NOT an application of P.parallel to an
arbitrary Hom bundle. -/
public theorem CommonUnitRefinement.prepared_conormal_compatibility
    (P : PreparedCover E X J (Fin 1))
    {f : X → ℂ} {m : ℕ} (B : RootAtlas E X K P.Z Ω f m)
    {A : Type} (L : CommonUnitRefinement P.scalarDefiningCover B.toScalarDefiningCover A)
    (hthin : interior P.Z = ∅) (i k : A)
    (p : StalkOverlapPoints P.Z L.domain i k) :
    Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, E) P.Z (p : X))
      (L.coefficientGerm i p p.property.2.1 *
        holomorphicConstant 𝓘(ℂ, E) ({(p : X)} : Set X)
          (P.T (L.source i) (L.source k) (L.sourceOverlapPoint i k p) 0 0)) =
    Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, E) P.Z (p : X))
      (holomorphicConstant 𝓘(ℂ, E) ({(p : X)} : Set X)
          (B.transition (L.target i) (L.target k) p) *
        L.coefficientGerm k p p.property.2.2) := by
  let q := L.sourceOverlapPoint i k p
  have hsource (a : A) (ha : (p : X) ∈ L.domain a) :
      L.sourceGerm a p ha =
        P.initialScalarGerm (L.source a) p (L.in_source a ha) := by
    apply Subtype.ext
    rfl
  have hfirst : L.sourceGerm i p p.property.2.1 -
      holomorphicConstant 𝓘(ℂ, E) ({(p : X)} : Set X)
        (P.T (L.source i) (L.source k) q 0 0) *
      L.sourceGerm k p p.property.2.2 ∈ centerStalkIdeal 𝓘(ℂ, E) P.Z (p : X) ^ 2 := by
    rw [hsource i p.property.2.1, hsource k p.property.2.2]
    exact P.initialScalar_firstOrder (L.source i) (L.source k) q
  have hloc := locallyConstant_on_open_eventually_eq
    (B.domain (L.target i) ∩ B.domain (L.target k))
    ((B.isOpen (L.target i)).inter (B.isOpen (L.target k)))
    (B.transition (L.target i) (L.target k))
    (B.locally_constant (L.target i) (L.target k)) (p : X)
    ⟨L.in_target i p.property.2.1, L.in_target k p.property.2.2⟩
  have hexact : L.targetGerm i p p.property.2.1 =
      holomorphicConstant 𝓘(ℂ, E) ({(p : X)} : Set X)
        (B.transition (L.target i) (L.target k) p) *
      L.targetGerm k p p.property.2.2 := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    change ∀ᶠ x in 𝓝ˢ ({(p : X)} : Set X),
      B.coord (L.target i) x =
        B.transition (L.target i) (L.target k) p * B.coord (L.target k) x
    rw [nhdsSet_singleton]
    filter_upwards [(L.isOpen i).mem_nhds p.property.2.1,
      (L.isOpen k).mem_nhds p.property.2.2, hloc] with x hxi hxk htx
    rw [B.equation (L.target i) (L.target k) x
      ⟨L.in_target i hxi, L.in_target k hxk⟩, htx]
  rw [L.targetGerm_eq i p p.property.2.1,
    L.targetGerm_eq k p p.property.2.2] at hexact
  have hcancel : Function.Injective
      (fun a : HolomorphicAlong 𝓘(ℂ, E) ({(p : X)} : Set X) =>
        a * L.sourceGerm k p p.property.2.2) :=
    scalarPointGerm_mul_injective_of_empty_interior P.Z (L.domain k) hthin (L.isOpen k)
      (P.scalarDefiningCover.coord (L.source k))
      ((P.scalarDefiningCover.holomorphic (L.source k)).mono (L.in_source k))
      (fun x hx hxZ h => hxZ ((P.scalarDefiningCover.zero_iff (L.source k) x
        (L.in_source k hx)).mp h)) p p.property.2.2
  exact conormal_comparison_relation (centerStalkIdeal 𝓘(ℂ, E) P.Z (p : X))
    (L.sourceGerm i p p.property.2.1) (L.sourceGerm k p p.property.2.2)
    (L.coefficientGerm i p p.property.2.1) (L.coefficientGerm k p p.property.2.2)
    (holomorphicConstant 𝓘(ℂ, E) ({(p : X)} : Set X)
      (P.T (L.source i) (L.source k) q 0 0))
    (holomorphicConstant 𝓘(ℂ, E) ({(p : X)} : Set X)
      (B.transition (L.target i) (L.target k) p))
    (L.sourceGerm_generates k p ⟨p.property.1, p.property.2.2⟩)
    hcancel hfirst hexact

end Prepared

end
end Ueda.Main
