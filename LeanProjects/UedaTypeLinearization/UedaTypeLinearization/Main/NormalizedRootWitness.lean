module

public import UedaTypeLinearization.Main.FlatRootComparison
public import UedaTypeLinearization.Main.WeightedPowerMap

/-! Normalize the actual root functions by the locally constant comparison
on the reduced centre. The first-order difference is in I_C^2, because
the coefficient difference vanishes along a whole centre neighborhood.
The normalized exact system supplies every independent finite-order
witness; no compatibility of arbitrarily chosen finite witnesses is used. -/

@[expose] public section
open Set Filter
open scoped Topology Manifold ContDiff
namespace Ueda.Main
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {X J R : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  (P : PreparedCover (ℂ × ℂ) X J (Fin 1))

theorem PreparedCover.initialScalarGerm_eq_coordinate (j : J) (p : X) (hp : p ∈ P.V j) :
    P.initialScalarGerm j p hp =
      manifoldPointCoordinates (P.V j) (P.hV j) (P.s j) (P.hs j) p hp 0 := by
  apply Subtype.ext
  rw [manifoldPointCoordinates_val]
  rfl

/-- An exact system on a refinement, normalized to P at first order.
The transition equation is stated as an actual germ equality near each
centre-overlap point, precisely what the section/stalk criterion uses. -/
structure RefinedExactScalarSystem (R : Type) where
  domain : R → Set X
  isOpen : ∀ r, IsOpen (domain r)
  source : R → J
  subordinate : ∀ r, domain r ⊆ P.V (source r)
  covers : P.Z ⊆ ⋃ r, domain r
  coord : R → X → ℂ
  holomorphic : ∀ r, ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ (coord r) (domain r)
  zero_iff : ∀ r x, x ∈ domain r → (coord r x = 0 ↔ x ∈ P.Z)
  firstOrder : ∀ r x (hx : x ∈ P.Z ∩ domain r),
    scalarPointGerm (domain r) (isOpen r) (coord r) (holomorphic r) x hx.2 -
      P.initialScalarGerm (source r) x (subordinate r hx.2) ∈
        centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) P.Z x ^ 2
  linear : ∀ r s (p : StalkOverlapPoints P.Z domain r s),
    ∀ᶠ x in 𝓝 (p : X), coord r x =
      P.T (source r) (source s)
        (refinedStalkPoint P.Z P.V domain source subordinate r s p) 0 0 * coord s x

namespace RefinedExactScalarSystem
variable {P} (H : RefinedExactScalarSystem P R)

def tuple (r : R) (x : X) : EuclideanSpace ℂ (Fin 1) :=
  WithLp.toLp 2 (fun _ => H.coord r x)

theorem tuple_holomorphic (r : R) :
    ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, EuclideanSpace ℂ (Fin 1)) ∞ (H.tuple r) (H.domain r) := by
  have hpi : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin 1 → ℂ) ∞
      (fun x _ => H.coord r x) (H.domain r) :=
    contMDiffOn_pi_module_iff.mpr (fun _ => H.holomorphic r)
  let Q : (Fin 1 → ℂ) →L[ℂ] EuclideanSpace ℂ (Fin 1) :=
    (WithLp.linearEquiv 2 ℂ (Fin 1 → ℂ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact Q.contMDiff.comp_contMDiffOn hpi

theorem tuple_point (r : R) (x : X) (hx : x ∈ H.domain r) (i : Fin 1) :
    manifoldPointCoordinates (H.domain r) (H.isOpen r) (H.tuple r)
      (H.tuple_holomorphic r) x hx i =
        scalarPointGerm (H.domain r) (H.isOpen r) (H.coord r) (H.holomorphic r) x hx := by
  apply Subtype.ext
  rw [manifoldPointCoordinates_val, scalarPointGerm_val]
  rfl

include H in
theorem infiniteType (hadmissible : ∀ W, P.admissible W) : P.InfiniteType := by
  let Tref := refinedSectionStalkTransition P.Z P.V H.domain H.source H.subordinate P.T
  let w := sectionPolynomialSystem P.Z H.domain H.isOpen Tref H.tuple H.tuple_holomorphic
  have hin : InIdeal (fixedSectionStalkCover 𝓘(ℂ, ℂ × ℂ) P.Z H.domain H.isOpen Tref) w := by
    apply sectionPolynomialSystem_inIdeal P.Z H.domain H.isOpen Tref H.tuple H.tuple_holomorphic
    intro r x hx
    apply PiLp.ext
    intro i
    exact (H.zero_iff r x hx.2).mpr hx.1
  have hfirst : Agree (fixedSectionStalkCover 𝓘(ℂ, ℂ × ℂ) P.Z H.domain H.isOpen Tref) 2 w
      ((fixedSectionStalkPullback 𝓘(ℂ, ℂ × ℂ) P.Z P.V H.domain P.hV H.isOpen
        H.source H.subordinate P.T).system
          (sectionPolynomialSystem P.Z P.V P.hV P.T P.s P.hs)) := by
    intro r i
    apply (P.localLaws.steinPower H.domain H.isOpen H.source H.subordinate
      (fun r => hadmissible (H.domain r))) r 2
    intro p
    rw [map_sub]
    change manifoldPointCoordinates (H.domain r) (H.isOpen r) (H.tuple r)
      (H.tuple_holomorphic r) (p.val : X) p.property i -
      manifoldPointCoordinates (P.V (H.source r)) (P.hV (H.source r))
        (P.s (H.source r)) (P.hs (H.source r)) (p.val : X) (H.subordinate r p.property) i ∈ _
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    rw [hi, H.tuple_point, ← P.initialScalarGerm_eq_coordinate]
    exact H.firstOrder r p.val ⟨p.val.property, p.property⟩
  have heq : ∀ r s (p : StalkOverlapPoints P.Z H.domain r s),
      ∀ᶠ x in 𝓝 (p : X),
        (fun i => H.tuple r x i) = (Tref r s p).mulVec (fun i => H.tuple s x i) := by
    intro r s p
    filter_upwards [H.linear r s p] with x hx
    funext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    rw [hi]
    simpa only [tuple, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_one, Tref,
      refinedSectionStalkTransition] using hx
  have hz := section_discrepancy_zero_of_eventual_linear P.Z H.domain H.isOpen Tref
    H.tuple H.tuple_holomorphic heq
  intro n
  exact ⟨{
    Index := R
    neighborhood := H.domain
    isOpen := H.isOpen
    chartAdmissible := fun r => hadmissible (H.domain r)
    indexMap := H.source
    subordinate := H.subordinate
    covers := fun p => mem_iUnion.mp (H.covers p.property)
    witness := w
    inIdeal := hin
    firstOrder := hfirst
    higherType := exact_linear_hasType _ w hz ((n + 1) + 1)
  }⟩

end RefinedExactScalarSystem

variable {K A : Type} {Ω : Set X} {f : X → ℂ} {m : ℕ}
  (B : RootAtlas (ℂ × ℂ) X K P.Z Ω f m)
  (L : CommonUnitRefinement P.scalarDefiningCover B.toScalarDefiningCover A)
  (H : ConstantUnitRefinement P B L R)

namespace ConstantUnitRefinement

def coord (r : R) (x : X) : ℂ := (H.constant r)⁻¹ * B.coord (L.target (H.index r)) x

theorem holomorphic (r : R) :
    ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ (H.coord P B L r) (H.domain r) :=
  contMDiffOn_const.mul ((B.holomorphic _).mono ((H.subordinate r).trans (L.in_target _)))

theorem zero_iff (r : R) (x : X) (hx : x ∈ H.domain r) :
    H.coord P B L r x = 0 ↔ x ∈ P.Z := by
  rw [coord, mul_eq_zero, inv_eq_zero, or_iff_right (H.nonzero r)]
  exact B.zero_iff _ x (L.in_target _ (H.subordinate r hx))

theorem firstOrder (r : R) (x : X) (hx : x ∈ P.Z ∩ H.domain r) :
    scalarPointGerm (H.domain r) (H.isOpen r) (H.coord P B L r) (H.holomorphic P B L r) x hx.2 -
      P.initialScalarGerm (L.source (H.index r)) x
        (L.in_source _ (H.subordinate r hx.2)) ∈ centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) P.Z x ^ 2 := by
  let i := H.index r
  let s : X → ℂ := P.scalarDefiningCover.coord (L.source i)
  have hs : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ s (H.domain r) :=
    (P.scalarDefiningCover.holomorphic _).mono ((H.subordinate r).trans (L.in_source i))
  let a : X → ℂ := fun y => (H.constant r)⁻¹ * L.coefficient i y - 1
  have ha : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ a (H.domain r) :=
    (contMDiffOn_const.mul ((L.holomorphic i).mono (H.subordinate r))).sub contMDiffOn_const
  let sg := scalarPointGerm (H.domain r) (H.isOpen r) s hs x hx.2
  let ag := scalarPointGerm (H.domain r) (H.isOpen r) a ha x hx.2
  have hag : ag ∈ centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) P.Z x := by
    apply scalarPointGerm_mem_center_of_vanishing P.Z (H.domain r) (H.isOpen r) a ha _ x hx
    intro y hy
    dsimp only [a]
    rw [H.on_center r y hy, inv_mul_cancel₀ (H.nonzero r), sub_self]
  have hsg : sg ∈ centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) P.Z x := by
    apply scalarPointGerm_mem_center_of_vanishing P.Z (H.domain r) (H.isOpen r) s hs _ x hx
    intro y hy
    exact (P.scalarDefiningCover.zero_iff _ y (L.in_source i (H.subordinate r hy.2))).mpr hy.1
  have he : scalarPointGerm (H.domain r) (H.isOpen r) (H.coord P B L r)
      (H.holomorphic P B L r) x hx.2 -
        P.initialScalarGerm (L.source i) x (L.in_source i (H.subordinate r hx.2)) = ag * sg := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    change ∀ᶠ y in 𝓝ˢ ({x} : Set X),
      H.coord P B L r y - s y = a y * s y
    rw [nhdsSet_singleton]
    filter_upwards [(H.isOpen r).mem_nhds hx.2] with y hy
    change (H.constant r)⁻¹ * B.coord (L.target i) y - s y =
      ((H.constant r)⁻¹ * L.coefficient i y - 1) * s y
    rw [L.equation i y (H.subordinate r hy)]
    ring
  rw [he, pow_two]
  exact Ideal.mul_mem_mul hag hsg

theorem linear (hthin : interior P.Z = ∅)
    (r s : R) (p : StalkOverlapPoints P.Z H.domain r s) :
    ∀ᶠ x in 𝓝 (p : X), H.coord P B L r x =
      P.T (L.source (H.index r)) (L.source (H.index s))
        ⟨p.val, p.property.1, L.in_source _ (H.subordinate r p.property.2.1),
          L.in_source _ (H.subordinate s p.property.2.2)⟩ 0 0 * H.coord P B L s x := by
  let i := H.index r
  let k := H.index s
  let q : StalkOverlapPoints P.Z P.V (L.source i) (L.source k) :=
    ⟨p.val, p.property.1, L.in_source i (H.subordinate r p.property.2.1),
      L.in_source k (H.subordinate s p.property.2.2)⟩
  have hcmp := L.coefficient_value_compatibility P B hthin i k p
    ⟨p.property.1, H.subordinate r p.property.2.1, H.subordinate s p.property.2.2⟩
  rw [H.on_center r p ⟨p.property.1, p.property.2.1⟩,
    H.on_center s p ⟨p.property.1, p.property.2.2⟩] at hcmp
  have hweight : (H.constant r)⁻¹ * B.transition (L.target i) (L.target k) p =
      P.T (L.source i) (L.source k) q 0 0 * (H.constant s)⁻¹ := by
    apply (mul_left_cancel₀ (H.nonzero r))
    rw [← mul_assoc, mul_inv_cancel₀ (H.nonzero r), one_mul,
      ← mul_assoc, hcmp, mul_assoc, mul_inv_cancel₀ (H.nonzero s), mul_one]
  have hp : (p : X) ∈ B.domain (L.target i) ∩ B.domain (L.target k) :=
    ⟨L.in_target i (H.subordinate r p.property.2.1), L.in_target k (H.subordinate s p.property.2.2)⟩
  have hlc := locallyConstant_on_open_eventually_eq
    (B.domain (L.target i) ∩ B.domain (L.target k))
    ((B.isOpen _).inter (B.isOpen _)) (B.transition (L.target i) (L.target k))
    (B.locally_constant _ _) (p : X) hp
  filter_upwards [((B.isOpen _).inter (B.isOpen _)).mem_nhds hp, hlc] with x hx he
  change (H.constant r)⁻¹ * B.coord (L.target i) x =
    P.T (L.source i) (L.source k) q 0 0 * ((H.constant s)⁻¹ * B.coord (L.target k) x)
  rw [B.equation _ _ x hx, he, ← mul_assoc, hweight, mul_assoc]

def toExactScalarSystem (hthin : interior P.Z = ∅) : RefinedExactScalarSystem P R where
  domain := H.domain
  isOpen := H.isOpen
  source r := L.source (H.index r)
  subordinate r := (H.subordinate r).trans (L.in_source _)
  covers := H.covers
  coord := H.coord P B L
  holomorphic := H.holomorphic P B L
  zero_iff := H.zero_iff P B L
  firstOrder := H.firstOrder P B L
  linear := H.linear P B L hthin

end ConstantUnitRefinement

include B in
/-- An arbitrary exact root atlas is normalized to the separately
prescribed first-order frames before it is used as a finite-type witness. -/
theorem PreparedCover.infiniteType_of_rootAtlas
    (hmax : Background.CompactReducedNormRigidity X)
    (hC : Geometry.ReducedAnalyticCurve P.Z) (hthin : interior P.Z = ∅)
    (hadmissible : ∀ W, P.admissible W) : P.InfiniteType := by
  obtain ⟨t, ⟨L⟩⟩ := P.scalarDefiningCover.exists_finite_commonUnitRefinement
    B.toScalarDefiningCover P.hZ
  obtain ⟨u, ⟨H⟩⟩ := L.exists_constantUnitRefinement P B hmax hC hthin
  exact (H.toExactScalarSystem P B L hthin).infiniteType hadmissible

theorem PreparedCover.infiniteType_of_divisorFunction
    (F : DivisorFunction (ℂ × ℂ) X P.Z m) (hm : 0 < m)
    (hmax : Background.CompactReducedNormRigidity X)
    (hC : Geometry.ReducedAnalyticCurve P.Z) (hthin : interior P.Z = ∅)
    (hadmissible : ∀ W, P.admissible W) : P.InfiniteType := by
  obtain ⟨s, ⟨B⟩⟩ := P.exists_finite_rootAtlas_of_pointIdeals F.domain F.isOpen F.contains
    hthin F.toFun F.holomorphic m hm F.multiplicity
  exact P.infiniteType_of_rootAtlas B hmax hC hthin hadmissible

end
end Ueda.Main
