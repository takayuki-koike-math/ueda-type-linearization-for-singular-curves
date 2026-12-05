module

public import UedaTypeLinearization.Main.PreparedCover

/-!
# The converse: an exact system has every finite type

Source status: NOT compiled in this session.

The converse is implemented on the existing section/stalk model, with an
explicit admissible-neighborhood basis. The independent representative may
be chosen to be the same linearized system at every degree. This is not an
assumption that arbitrary independently chosen representatives are coherent.

The identification of this finite-order condition with triviality of a
formal line bundle on C_infinity (Remark 3.5) is not formalized here.
-/

open scoped Topology Manifold ContDiff BigOperators
open Set TopologicalSpace Filter

namespace Ueda.Main

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section RingCover

variable {J ι : Type*} [Fintype ι]

/-- Zero discrepancy belongs to every ideal power. -/
public theorem exact_linear_hasType (C : RingCover J ι) (u : LocalSystem C)
    (hlinear : ∀ j k i, Discrepancy C u j k i = 0) (m : ℕ) : HasType C m u := by
  intro j k i
  rw [hlinear j k i]
  exact (C.overlapIdeal j k ^ (m + 1)).zero_mem

end RingCover

section Germs

variable {E X J ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [Fintype ι] [DecidableEq ι]

/-- Constant-matrix equations near each center-overlap point imply zero
discrepancy in the actual product of holomorphic point rings. This is the
reverse direction of the inherited point-germ realization argument. -/
public theorem section_discrepancy_zero_of_eventual_linear
    (Z : Set X) (V : J → Set X) (hV : ∀ j, IsOpen (V j))
    (T : ∀ j k, StalkOverlapPoints Z V j k → Matrix ι ι ℂ)
    (u : J → X → EuclideanSpace ℂ ι)
    (hu : ∀ j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (u j) (V j))
    (heq : ∀ (j k : J) (p : StalkOverlapPoints Z V j k),
      ∀ᶠ x in 𝓝 (p : X),
        (fun i => u j x i) = (T j k p).mulVec (fun i => u k x i)) :
    ∀ j k i, Discrepancy (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T)
      (sectionPolynomialSystem Z V hV T u hu) j k i = 0 := by
  intro j k i
  funext p
  -- Expose the dependent family before evaluating its finite sum.
  -- A sum of functions is not definitionally its pointwise sum.
  change ((∑ l, fun q : StalkOverlapPoints Z V j k =>
      holomorphicConstant 𝓘(ℂ, E) ({(q : X)} : Set X) (T j k q i l) *
        sectionPointRestriction 𝓘(ℂ, E) (V k) (q : X) q.property.2.2
          (sectionPolynomialSystem Z V hV T u hu k l)) p -
      sectionPointRestriction 𝓘(ℂ, E) (V j) (p : X) p.property.2.1
        (sectionPolynomialSystem Z V hV T u hu j i)) = 0
  rw [Finset.sum_apply]
  change (∑ l, holomorphicConstant 𝓘(ℂ, E) ({(p : X)} : Set X) (T j k p i l) *
    sectionPointRestriction 𝓘(ℂ, E) (V k) (p : X) p.property.2.2
      (sectionPolynomialSystem Z V hV T u hu k l)) -
    sectionPointRestriction 𝓘(ℂ, E) (V j) (p : X) p.property.2.1
      (sectionPolynomialSystem Z V hV T u hu j i) = 0
  apply sub_eq_zero.mpr
  apply Subtype.ext
  change (holomorphicAlongSubring 𝓘(ℂ, E) ({(p : X)} : Set X)).subtype
    (∑ l, holomorphicConstant 𝓘(ℂ, E) ({(p : X)} : Set X) (T j k p i l) *
      sectionPointRestriction 𝓘(ℂ, E) (V k) (p : X) p.property.2.2
        (sectionPolynomialSystem Z V hV T u hu k l)) =
    (holomorphicAlongSubring 𝓘(ℂ, E) ({(p : X)} : Set X)).subtype
      (sectionPointRestriction 𝓘(ℂ, E) (V j) (p : X) p.property.2.1
        (sectionPolynomialSystem Z V hV T u hu j i))
  simp only [map_sum, map_mul]
  have hr (a : J) (ha : (p : X) ∈ V a) (l : ι) :
      (sectionPointRestriction 𝓘(ℂ, E) (V a) (p : X) ha
        (sectionPolynomialSystem Z V hV T u hu a l)).val =
      ((fun x => u a x l) : Germ (𝓝ˢ ({(p : X)} : Set X)) ℂ) := by
    change restrictFunctionGerm _
      ((fun x => normalEuclideanBasis.repr (u a x) l) : Germ (𝓝ˢ (V a)) ℂ) = _
    simp only [restrictFunctionGerm_ofFun, normalEuclideanBasis_repr]
  change (∑ l,
      ((fun _ : X => T j k p i l) : Germ (𝓝ˢ ({(p : X)} : Set X)) ℂ) *
      (sectionPointRestriction 𝓘(ℂ, E) (V k) (p : X) p.property.2.2
        (sectionPolynomialSystem Z V hV T u hu k l)).val) =
    (sectionPointRestriction 𝓘(ℂ, E) (V j) (p : X) p.property.2.1
      (sectionPolynomialSystem Z V hV T u hu j i)).val
  simp only [hr]
  rw [functionGerm_mulVec (𝓝ˢ ({(p : X)} : Set X))
    (fun _ : X => T j k p) (fun x l => u k x l) i]
  apply Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  -- Work pointwise and expand the matrix product to its coordinate sum.
  -- This avoids matching eta-expanded vectors inside an eventual equality.
  filter_upwards [heq j k p] with x hx
  simpa only [Matrix.mulVec_apply_eq_sum] using (congrFun hx i).symm

end Germs

variable {E X J ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [Fintype J] [Fintype ι] [DecidableEq ι]

/-- The additional local topological/Stein input for refining a linearized
cover to charts on which the inherited Cartan section-power law applies.
It does not mention a corrected system, finite order, or linearization. -/
@[expose] public def PreparedCover.AdmissibleBasis (P : PreparedCover E X J ι) : Prop :=
  ∀ p : ↥P.Z, ∀ W : Set X, IsOpen W → (p : X) ∈ W →
    ∃ U : Set X, IsOpen U ∧ P.admissible U ∧ (p : X) ∈ U ∧ U ⊆ W

/-- An exact finite-cover system gives all the independent finite-type
witnesses required by the inherited criterion. The first-order congruence
is reflected from point ideals to section ideals only on admissible charts. -/
public theorem LinearizedSystem.infiniteType
    {P : PreparedCover E X J ι} (L : LinearizedSystem P)
    (hbasis : P.AdmissibleBasis) : P.InfiniteType := by
  classical
  choose rho hrho using
    (fun p : ↥P.Z => mem_iUnion.mp (L.covers p.property))
  choose W hW hadmiss hpoint hWL using
    (fun p : ↥P.Z => hbasis p (L.domain (rho p)) (L.isOpen (rho p)) (hrho p))
  have hWV : ∀ a, W a ⊆ P.V (rho a) :=
    fun a => (hWL a).trans (L.subordinate (rho a))
  let Tref := refinedSectionStalkTransition P.Z P.V W rho hWV P.T
  let u : ↥P.Z → X → EuclideanSpace ℂ ι := fun a => L.coord (rho a)
  have hu (a : ↥P.Z) :
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (u a) (W a) :=
    (L.holomorphic (rho a)).mono (hWL a)
  let witness := sectionPolynomialSystem P.Z W hW Tref u hu
  have hin : InIdeal (fixedSectionStalkCover 𝓘(ℂ, E) P.Z W hW Tref) witness := by
    apply sectionPolynomialSystem_inIdeal P.Z W hW Tref u hu
    intro a x hx
    exact (L.zero_iff (rho a) x (hWL a hx.2)).mpr hx.1
  have hfirst : Agree (fixedSectionStalkCover 𝓘(ℂ, E) P.Z W hW Tref) 2 witness
      ((fixedSectionStalkPullback 𝓘(ℂ, E) P.Z P.V W P.hV hW rho hWV P.T).system
        (sectionPolynomialSystem P.Z P.V P.hV P.T P.s P.hs)) := by
    intro a i
    apply (P.localLaws.steinPower W hW rho hWV hadmiss) a 2
    intro p
    rw [map_sub]
    change manifoldPointCoordinates (L.domain (rho a)) (L.isOpen (rho a))
      (L.coord (rho a)) (L.holomorphic (rho a)) (p.val : X) (hWL a p.property) i -
      manifoldPointCoordinates (P.V (rho a)) (P.hV (rho a))
        (P.s (rho a)) (P.hs (rho a)) (p.val : X) (hWV a p.property) i ∈ _
    exact (L.frame (rho a) (p.val : X) ⟨p.val.property, hWL a p.property⟩).2 i
  have heq : ∀ (a b : ↥P.Z) (p : StalkOverlapPoints P.Z W a b),
      ∀ᶠ x in 𝓝 (p : X),
        (fun i => u a x i) = (Tref a b p).mulVec (fun i => u b x i) := by
    intro a b p
    have hp : (p : X) ∈ L.domain (rho a) ∩ L.domain (rho b) :=
      ⟨hWL a p.property.2.1, hWL b p.property.2.2⟩
    have hlc := locallyConstant_on_open_eventually_eq
      (L.domain (rho a) ∩ L.domain (rho b))
      ((L.isOpen (rho a)).inter (L.isOpen (rho b)))
      (L.transition (rho a) (rho b)) (L.locally_constant (rho a) (rho b)) (p : X) hp
    have hmatch := L.matches_center (rho a) (rho b)
      (refinedStalkPoint P.Z P.V W rho hWV a b p) hp
    -- The refined point has the same underlying ambient point p.
    change L.transition (rho a) (rho b) (p : X) = Tref a b p at hmatch
    filter_upwards [((L.isOpen (rho a)).inter (L.isOpen (rho b))).mem_nhds hp, hlc]
      with x hx hc
    have h := L.equation (rho a) (rho b) x hx
    rw [hc, hmatch] at h
    exact h
  have hzero := section_discrepancy_zero_of_eventual_linear P.Z W hW Tref u hu heq
  intro n
  refine ⟨{
    Index := ↥P.Z
    neighborhood := W
    isOpen := hW
    chartAdmissible := hadmiss
    indexMap := rho
    subordinate := hWV
    covers := fun p => ⟨p, hpoint p⟩
    witness := witness
    inIdeal := hin
    firstOrder := hfirst
    higherType := exact_linear_hasType
      (fixedSectionStalkCover 𝓘(ℂ, E) P.Z W hW Tref) witness hzero ((n + 1) + 1)
  }⟩

/-- A genuine equivalence in the explicit prepared-cover model. This is
not yet the original geometric theorem about all reduced compact curves. -/
public theorem PreparedCover.infiniteType_iff_linearized
    (P : PreparedCover E X J ι) (hbasis : P.AdmissibleBasis)
    (control : SmallDivisorControl P.K P.D) :
    P.InfiniteType ↔ Nonempty (LinearizedSystem P) := by
  constructor
  · intro h
    exact P.linearize h control
  · rintro ⟨L⟩
    exact L.infiniteType hbasis

end

end Ueda.Main
