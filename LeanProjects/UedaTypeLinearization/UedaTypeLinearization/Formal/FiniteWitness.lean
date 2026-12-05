module

public import UedaTypeLinearization.Formal.System

/-! From compatible formal units to actual independent finite-order
systems. Representatives, domains, first-order agreement, and overlap
orders are constructed. Pointwise powers are reflected to product-stalk
powers using the existing uniformly finite generation theorem. -/

@[expose] public section
open Set Filter TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {X J R : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1))

structure FiniteSystem (q : ℕ) (R : Type) where
  domain : R → Set X
  isOpen : ∀ r, IsOpen (domain r)
  source : R → J
  subordinate : ∀ r, domain r ⊆ P.V (source r)
  covers : P.Z ⊆ ⋃ r, domain r
  coord : R → X → ℂ
  holomorphic : ∀ r, ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ (coord r) (domain r)
  vanishes : ∀ r x, x ∈ P.Z ∩ domain r → coord r x = 0
  firstOrder : ∀ r x (hx : x ∈ P.Z ∩ domain r),
    Main.scalarPointGerm (domain r) (isOpen r) (coord r) (holomorphic r) x hx.2 -
      P.initialScalarGerm (source r) x (subordinate r hx.2) ∈
        centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) P.Z x ^ 2
  order : ∀ r s (p : StalkOverlapPoints P.Z domain r s),
    holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X)
      (P.T (source r) (source s)
        (refinedStalkPoint P.Z P.V domain source subordinate r s p) 0 0) *
      Main.scalarPointGerm (domain s) (isOpen s) (coord s) (holomorphic s) p p.property.2.2 -
      Main.scalarPointGerm (domain r) (isOpen r) (coord r) (holomorphic r) p p.property.2.1 ∈
        centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) P.Z (p : X) ^ (q + 1)

namespace FiniteSystem
variable {P} {q : ℕ} (H : FiniteSystem P q R)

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
        Main.scalarPointGerm (H.domain r) (H.isOpen r) (H.coord r) (H.holomorphic r) x hx := by
  apply Subtype.ext
  rw [manifoldPointCoordinates_val, Main.scalarPointGerm_val]
  rfl

theorem section_point (r : R) (x : X) (hx : x ∈ H.domain r) (i : Fin 1) :
    sectionPointRestriction 𝓘(ℂ, ℂ × ℂ) (H.domain r) x hx
      (sectionPolynomialSystem P.Z H.domain H.isOpen
        (refinedSectionStalkTransition P.Z P.V H.domain H.source H.subordinate P.T)
        H.tuple H.tuple_holomorphic r i) =
      Main.scalarPointGerm (H.domain r) (H.isOpen r) (H.coord r) (H.holomorphic r) x hx := by
  apply Subtype.ext
  change restrictFunctionGerm _
    ((fun y => normalEuclideanBasis.repr (H.tuple r y) i) : Germ (𝓝ˢ (H.domain r)) ℂ) = _
  simp only [restrictFunctionGerm_ofFun, normalEuclideanBasis_repr]
  rfl

def toRaw {m : ℕ} (H : FiniteSystem P (m + 1) R)
    (hadmissible : ∀ W, P.admissible W) :
    RawHigherTypeSystem 𝓘(ℂ, ℂ × ℂ) P.V P.hV P.T P.admissible
      (sectionPolynomialSystem P.Z P.V P.hV P.T P.s P.hs) m := by
  let Tref := refinedSectionStalkTransition P.Z P.V H.domain H.source H.subordinate P.T
  let w := sectionPolynomialSystem P.Z H.domain H.isOpen Tref H.tuple H.tuple_holomorphic
  have hin : InIdeal (fixedSectionStalkCover 𝓘(ℂ, ℂ × ℂ) P.Z H.domain H.isOpen Tref) w := by
    apply sectionPolynomialSystem_inIdeal P.Z H.domain H.isOpen Tref H.tuple H.tuple_holomorphic
    intro r x hx
    apply PiLp.ext
    intro i
    exact H.vanishes r x hx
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
  have htype : HasType (fixedSectionStalkCover 𝓘(ℂ, ℂ × ℂ) P.Z H.domain H.isOpen Tref)
      (m + 1) w := by
    intro r s i
    apply (mem_ideal_pi_pow_iff
      (fun p : StalkOverlapPoints P.Z H.domain r s => centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) P.Z (p : X))
      (fun p (_ : Fin 1) => P.initialScalarGerm (H.source r) p (H.subordinate r p.property.2.1))
      (fun p => by
        rw [Set.range_const]
        exact P.scalarDefiningCover.generates (H.source r) p
          ⟨p.property.1, H.subordinate r p.property.2.1⟩) ((m + 1) + 1) _).mpr
    intro p
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    change ((∑ l : Fin 1, fun z : StalkOverlapPoints P.Z H.domain r s =>
      holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(z : X)} : Set X) (Tref r s z 0 l) *
        sectionPointRestriction 𝓘(ℂ, ℂ × ℂ) (H.domain s) (z : X) z.property.2.2 (w s l)) p -
      sectionPointRestriction 𝓘(ℂ, ℂ × ℂ) (H.domain r) (p : X) p.property.2.1 (w r 0)) ∈ _
    rw [Finset.sum_apply, Fin.sum_univ_one]
    change holomorphicConstant _ _ (Tref r s p 0 0) *
      sectionPointRestriction _ _ _ _ (w s 0) - sectionPointRestriction _ _ _ _ (w r 0) ∈ _
    rw [H.section_point, H.section_point]
    exact H.order r s p
  exact {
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
    higherType := htype
  }

end FiniteSystem

namespace RefinedSystem
variable {P} (H : RefinedSystem P R)

theorem representative_normalized (r : R) (n : ℕ)
    (p : Conormal.centerOpen P.Z (H.domain r) (H.isOpen r))
    (A : NearRepresentative (((H.coefficient r).val.val n)) p)
    (x : X) (hx : x ∈ P.Z ∩ A.domain) :
    Main.scalarPointGerm A.domain A.isOpen A.func A.holomorphic x hx.2 - 1 ∈
      centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) P.Z x := by
  let z : Conormal.centerOpen P.Z (H.domain r) (H.isOpen r) :=
    ⟨⟨x, hx.1⟩, A.trace_subset x hx⟩
  have hr := congrArg (pointTruncate (E := ℂ × ℂ) P.Z (Nat.zero_le n) z.val) (A.represents x hx)
  have hc := congrArg (fun a : Section (E := ℂ × ℂ) P.Z 0 _ => a.val z)
    (project_compatible P.Z _ (H.coefficient r).val (Nat.zero_le n))
  have hn := congrArg (fun a : Section (E := ℂ × ℂ) P.Z 0 _ => a.val z) (H.normalized r)
  have he : Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) P.Z x ^ (0 + 1))
      (Main.scalarPointGerm A.domain A.isOpen A.func A.holomorphic x hx.2) = 1 :=
    hr.trans (hc.trans hn)
  simpa only [Nat.zero_add, pow_one] using (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mp he

def finiteSystem (q : ℕ) : FiniteSystem P q ↥P.Z := by
  classical
  choose rho hrho using (fun p : ↥P.Z => mem_iUnion.mp (H.covers p.property))
  let sec (p : ↥P.Z) := ((H.coefficient (rho p)).val.val q)
  let A (p : ↥P.Z) := Classical.choice ((sec p).exists_nearRepresentative ⟨p, hrho p⟩)
  let W (p : ↥P.Z) := (A p).domain ∩ H.domain (rho p)
  have hW (p : ↥P.Z) : IsOpen (W p) := (A p).isOpen.inter (H.isOpen (rho p))
  let src (p : ↥P.Z) := H.source (rho p)
  have hWV (p : ↥P.Z) : W p ⊆ P.V (src p) :=
    inter_subset_right.trans (H.subordinate (rho p))
  let a (p : ↥P.Z) := (A p).func
  let s (p : ↥P.Z) := P.scalarDefiningCover.coord (src p)
  have ha (p : ↥P.Z) : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ (a p) (W p) :=
    (A p).holomorphic.mono inter_subset_left
  have hs (p : ↥P.Z) : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ (s p) (W p) :=
    (P.scalarDefiningCover.holomorphic (src p)).mono (hWV p)
  let f (p : ↥P.Z) (x : X) := a p x * s p x
  have hf (p : ↥P.Z) := (ha p).mul (hs p)
  have hsg (p : ↥P.Z) (x : X) (hx : x ∈ W p) :
      Main.scalarPointGerm (W p) (hW p) (s p) (hs p) x hx =
        P.initialScalarGerm (src p) x (hWV p hx) := rfl
  have hfg (p : ↥P.Z) (x : X) (hx : x ∈ W p) :
      Main.scalarPointGerm (W p) (hW p) (f p) (hf p) x hx =
        Main.scalarPointGerm (A p).domain (A p).isOpen (A p).func (A p).holomorphic x hx.1 *
          P.initialScalarGerm (src p) x (hWV p hx) := rfl
  refine {
    domain := W
    isOpen := hW
    source := src
    subordinate := hWV
    covers := fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, (A ⟨p, hp⟩).point_mem, hrho ⟨p, hp⟩⟩
    coord := f
    holomorphic := hf
    vanishes := ?_
    firstOrder := ?_
    order := ?_
  }
  · intro p x hx
    change a p x * P.scalarDefiningCover.coord (src p) x = 0
    rw [(P.scalarDefiningCover.zero_iff (src p) x (hWV p hx.2)).mpr hx.1, mul_zero]
  · intro p x hx
    rw [hfg]
    have hnorm := H.representative_normalized (rho p) q ⟨p, hrho p⟩ (A p) x ⟨hx.1, hx.2.1⟩
    have hmem : P.initialScalarGerm (src p) x (hWV p hx.2) ∈
        centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) P.Z x := by
      rw [← P.scalarDefiningCover.generates (src p) x ⟨hx.1, hWV p hx.2⟩]
      exact Ideal.subset_span (mem_singleton _)
    have hid : ∀ b c : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({x} : Set X),
        b * c - c = (b - 1) * c := fun b c => by ring
    rw [hid, pow_two]
    exact Ideal.mul_mem_mul hnorm hmem
  · intro r t p
    let p' : StalkOverlapPoints P.Z H.domain (rho r) (rho t) :=
      ⟨p.val, p.property.1, p.property.2.1.2, p.property.2.2.2⟩
    have har := (A r).represents p ⟨p.property.1, p.property.2.1.1⟩
    have hat := (A t).represents p ⟨p.property.1, p.property.2.2.1⟩
    let mk := Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) P.Z (p : X) ^ (q + 1))
    let z := refinedStalkPoint P.Z P.V W src hWV r t p
    let sg := P.initialScalarGerm (src r) p (hWV r p.property.2.1)
    let tg := P.initialScalarGerm (src t) p (hWV t p.property.2.2)
    let c := holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X)
      (P.T (src r) (src t) z 0 0)
    have hl := congrArg (fun b : PointRing (E := ℂ × ℂ) P.Z q ⟨p.val, p.property.1⟩ => b * mk sg) har
    have hr := congrArg (fun b : PointRing (E := ℂ × ℂ) P.Z q ⟨p.val, p.property.1⟩ => mk c * (b * mk tg)) hat
    have he := hl.trans ((H.equation q (rho r) (rho t) p').trans hr.symm)
    dsimp only [mk] at he
    rw [← map_mul, ← map_mul, ← map_mul] at he
    rw [hfg, hfg]
    exact Ideal.Quotient.eq.mp he.symm

include H in
theorem infiniteType (hadmissible : ∀ W, P.admissible W) : P.InfiniteType := by
  intro n
  exact ⟨(H.finiteSystem ((n + 1) + 1)).toRaw hadmissible⟩

end RefinedSystem

theorem infiniteType_of_formal (H : HasFormalComparison P)
    (hadmissible : ∀ W, P.admissible W) : P.InfiniteType := by
  obtain ⟨R, ⟨H⟩⟩ := H
  exact H.infiniteType hadmissible

end
end Ueda.Formal


