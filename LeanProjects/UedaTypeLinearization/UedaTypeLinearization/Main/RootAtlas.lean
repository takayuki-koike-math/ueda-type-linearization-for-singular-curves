module

public import UedaTypeLinearization.Main.RootTransitions
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Finite root atlases from actual point-ideal multiplicities

Status: UNCOMPILED proof scripts. No build or kernel audit has succeeded.

The input `ScalarDefiningCover` is an ordinary holomorphic defining cover:
no linear transitions, roots, prescribed flat frames, or power equation
are part of that input. From (f)_p = I_{Z,p}^m, the construction extracts
local units, takes their roots, passes to a FINITE subcover by compactness,
and constructs locally constant roots-of-unity transitions on all actual
overlaps. The cocycle and diagonal identities are derived by cancellation
across the empty-interior centre.

This is the root-atlas portion of the reverse direction of Proposition
3.11. Identifying an analytic Cartier divisor with the point-ideal input,
and comparison with the separately prescribed flat structure, remain
separate tasks. In particular, the output is not a `LinearizedSystem P`.
-/

open scoped Topology Manifold ContDiff
open Set Filter

namespace Ueda.Main

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {E X J : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

/-- Ordinary local generators of the actual centre ideal. This input has
neither a transition function nor any root or linearization requirement.
The index type need not be finite; compactness will produce finite output. -/
public structure ScalarDefiningCover (E X J : Type)
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
    (Z Ω : Set X) where
  ambient_isOpen : IsOpen Ω
  domain : J → Set X
  isOpen : ∀ j, IsOpen (domain j)
  subordinate : ∀ j, domain j ⊆ Ω
  covers : Z ⊆ ⋃ j, domain j
  coord : J → X → ℂ
  holomorphic : ∀ j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (coord j) (domain j)
  zero_iff : ∀ j x, x ∈ domain j → (coord j x = 0 ↔ x ∈ Z)
  generates : ∀ j p (hp : p ∈ Z ∩ domain j),
    Ideal.span {(scalarPointGerm (domain j) (isOpen j) (coord j)
      (holomorphic j) p hp.2)} = centerStalkIdeal 𝓘(ℂ, E) Z p

variable {Z Ω : Set X}

public theorem ScalarDefiningCover.center_subset_ambient
    (C : ScalarDefiningCover E X J Z Ω) : Z ⊆ Ω := by
  intro p hp
  obtain ⟨j, hj⟩ := mem_iUnion.mp (C.covers hp)
  exact C.subordinate j hj

/-- On an overlap, both generators have the same principal point ideal.
At points not in Z both are units; on Z their common ideal is I_{Z,p}. -/
public theorem ScalarDefiningCover.overlap_pointIdeals
    (C : ScalarDefiningCover E X J Z Ω) (j k : J)
    (p : X) (hp : p ∈ C.domain j ∩ C.domain k) :
    Ideal.span {(scalarPointGerm (C.domain j ∩ C.domain k)
      ((C.isOpen j).inter (C.isOpen k)) (C.coord j)
      ((C.holomorphic j).mono inter_subset_left) p hp)} =
    Ideal.span {(scalarPointGerm (C.domain j ∩ C.domain k)
      ((C.isOpen j).inter (C.isOpen k)) (C.coord k)
      ((C.holomorphic k).mono inter_subset_right) p hp)} := by
  rw [scalarPointGerm_restrict (C.domain j) (C.domain j ∩ C.domain k)
      (C.isOpen j) ((C.isOpen j).inter (C.isOpen k)) inter_subset_left
      (C.coord j) (C.holomorphic j) p hp,
    scalarPointGerm_restrict (C.domain k) (C.domain j ∩ C.domain k)
      (C.isOpen k) ((C.isOpen j).inter (C.isOpen k)) inter_subset_right
      (C.coord k) (C.holomorphic k) p hp]
  by_cases hpZ : p ∈ Z
  · exact (C.generates j p ⟨hpZ, hp.1⟩).trans (C.generates k p ⟨hpZ, hp.2⟩).symm
  · have huj : IsUnit (scalarPointGerm (C.domain j) (C.isOpen j) (C.coord j)
        (C.holomorphic j) p hp.1) := by
      apply isUnit_holomorphicAlong_of_value_ne_zero
      exact fun h => hpZ ((C.zero_iff j p hp.1).mp h)
    have huk : IsUnit (scalarPointGerm (C.domain k) (C.isOpen k) (C.coord k)
        (C.holomorphic k) p hp.2) := by
      apply isUnit_holomorphicAlong_of_value_ne_zero
      exact fun h => hpZ ((C.zero_iff k p hp.2).mp h)
    obtain ⟨ej, hej⟩ := huj
    obtain ⟨ek, hek⟩ := huk
    rw [← hej, ← hek]
    have hj := span_singleton_mul_unit ej (1 : HolomorphicAlong 𝓘(ℂ, E) {p})
    have hk := span_singleton_mul_unit ek (1 : HolomorphicAlong 𝓘(ℂ, E) {p})
    simpa only [mul_one] using hj.trans hk.symm

/-- Output of the local-root and overlap construction. The finite-index
property is supplied by the finite-subcover theorem below, not built into
this structure. No prescribed flat frames are silently claimed. -/
public structure RootAtlas (E X J : Type)
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
    (Z Ω : Set X) (f : X → ℂ) (m : ℕ)
    extends ScalarDefiningCover E X J Z Ω where
  power_eq : ∀ j x, x ∈ domain j → coord j x ^ m = f x
  transition : J → J → X → ℂ
  locally_constant : ∀ j k,
    IsLocallyConstant (fun x : ↥(domain j ∩ domain k) => transition j k x)
  roots : ∀ j k x, x ∈ domain j ∩ domain k → transition j k x ^ m = 1
  unit_norm : ∀ j k x, x ∈ domain j ∩ domain k → ‖transition j k x‖ = 1
  equation : ∀ j k x, x ∈ domain j ∩ domain k →
    coord j x = transition j k x * coord k x
  diagonal : ∀ j x, x ∈ domain j → transition j j x = 1
  cocycle : ∀ j k l x, x ∈ (domain j ∩ domain k) ∩ domain l →
    transition j k x * transition k l x = transition j l x

/-- Intermediate construction: starting with local roots, the transition
functions, their local constancy, unitarity and cocycle laws are outputs. -/
public theorem ScalarDefiningCover.exists_rootAtlas_of_powers
    (C : ScalarDefiningCover E X J Z Ω) (hthin : interior Z = ∅)
    (f : X → ℂ) (m : ℕ) (hm : 0 < m)
    (hpowers : ∀ j x, x ∈ C.domain j → C.coord j x ^ m = f x) :
    Nonempty (RootAtlas E X J Z Ω f m) := by
  classical
  have htrans : ∀ j k : J, ∃ t : X → ℂ,
      IsLocallyConstant (fun x : ↥(C.domain j ∩ C.domain k) => t x) ∧
      (∀ x ∈ C.domain j ∩ C.domain k, t x ^ m = 1) ∧
      (∀ x ∈ C.domain j ∩ C.domain k, C.coord j x = t x * C.coord k x) := by
    intro j k
    exact exists_root_transition_of_pointIdeals Z (C.domain j ∩ C.domain k)
      hthin ((C.isOpen j).inter (C.isOpen k)) (C.coord j) (C.coord k)
      ((C.holomorphic j).mono inter_subset_left)
      ((C.holomorphic k).mono inter_subset_right) m hm
      (fun x hx hxZ h => hxZ ((C.zero_iff k x hx.2).mp h))
      (fun x hx => (hpowers j x hx.1).trans (hpowers k x hx.2).symm)
      (C.overlap_pointIdeals j k)
  choose t hloc hroot heq using htrans
  have hcont : ∀ j k, ContinuousOn (t j k) (C.domain j ∩ C.domain k) :=
    fun j k => continuousOn_of_locallyConstant_restriction _ _ (hloc j k)
  refine ⟨{
    toScalarDefiningCover := C
    power_eq := hpowers
    transition := t
    locally_constant := hloc
    roots := hroot
    unit_norm := fun j k x hx => norm_eq_one_of_root_of_unity _ m hm (hroot j k x hx)
    equation := heq
    diagonal := ?_
    cocycle := ?_
  }⟩
  · intro j
    apply root_transition_diagonal Z (C.domain j) hthin (C.isOpen j)
      (t j j) (C.coord j) ((hcont j j).mono (fun x hx => ⟨hx, hx⟩))
      (fun x hx hxZ h => hxZ ((C.zero_iff j x hx).mp h))
    exact fun x hx => heq j j x ⟨hx, hx⟩
  · intro j k l
    apply root_transition_cocycle Z ((C.domain j ∩ C.domain k) ∩ C.domain l)
      hthin (((C.isOpen j).inter (C.isOpen k)).inter (C.isOpen l))
      (t j k) (t k l) (t j l) (C.coord j) (C.coord k) (C.coord l)
      ((hcont j k).mono inter_subset_left)
      ((hcont k l).mono (fun x hx => ⟨hx.1.2, hx.2⟩))
      ((hcont j l).mono (fun x hx => ⟨hx.1.1, hx.2⟩))
      (fun x hx hxZ h => hxZ ((C.zero_iff l x hx.2).mp h))
      (fun x hx => heq j k x hx.1)
      (fun x hx => heq k l x ⟨hx.1.2, hx.2⟩)
      (fun x hx => heq j l x ⟨hx.1.1, hx.2⟩)

/-- Main reverse construction at the point-ideal level.

Input: ordinary defining functions, compact thin centre, holomorphic f,
and the actual point-ideal multiplicity (f)_p = I_{Z,p}^m at every p in Z.
Output: a FINITE defining cover with u_j^m=f, locally constant m-th-root
transitions, absolute value one, and full diagonal/cocycle equations.

Properness and surjectivity are not needed for this direction. The index
`↥t` is the finite subtype of the finite set of selected centre points. -/
public theorem ScalarDefiningCover.exists_finite_rootAtlas_of_pointIdeals
    (C : ScalarDefiningCover E X J Z Ω)
    (hcompact : IsCompact Z) (hthin : interior Z = ∅)
    (f : X → ℂ) (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f Ω)
    (m : ℕ) (hm : 0 < m)
    (hdiv : ∀ p (hp : p ∈ Z),
      Ideal.span {scalarPointGerm Ω C.ambient_isOpen f hf p (C.center_subset_ambient hp)} =
        centerStalkIdeal 𝓘(ℂ, E) Z p ^ m) :
    ∃ t : Finset Z, Nonempty (RootAtlas E X (↥t) Z Ω f m) := by
  classical
  have hlocal : ∀ p : Z, ∃ (W : Set X) (u : X → ℂ)
      (hW : IsOpen W) (hu : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ u W),
      (p : X) ∈ W ∧ W ⊆ Ω ∧
      (∀ x ∈ W, u x = 0 ↔ x ∈ Z) ∧
      (∀ q (hq : q ∈ Z ∩ W),
        Ideal.span {scalarPointGerm W hW u hu q hq.2} = centerStalkIdeal 𝓘(ℂ, E) Z q) ∧
      (∀ x ∈ W, u x ^ m = f x) := by
    intro p
    obtain ⟨j, hpj⟩ := mem_iUnion.mp (C.covers p.property)
    have hfj : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f (C.domain j) := hf.mono (C.subordinate j)
    have hpoint : Ideal.span {scalarPointGerm (C.domain j) (C.isOpen j) f hfj p hpj} =
        Ideal.span {(scalarPointGerm (C.domain j) (C.isOpen j) (C.coord j)
          (C.holomorphic j) p hpj ^ m)} := by
      calc
        Ideal.span {scalarPointGerm (C.domain j) (C.isOpen j) f hfj p hpj} =
            Ideal.span {(scalarPointGerm Ω C.ambient_isOpen f hf p
              (C.center_subset_ambient p.property))} := by
          rw [scalarPointGerm_restrict Ω (C.domain j) C.ambient_isOpen (C.isOpen j)
            (C.subordinate j) f hf p hpj]
        _ = centerStalkIdeal 𝓘(ℂ, E) Z p ^ m := hdiv p p.property
        _ = Ideal.span {(scalarPointGerm (C.domain j) (C.isOpen j) (C.coord j)
              (C.holomorphic j) p hpj)} ^ m := by rw [C.generates j p ⟨p.property, hpj⟩]
        _ = Ideal.span {(scalarPointGerm (C.domain j) (C.isOpen j) (C.coord j)
              (C.holomorphic j) p hpj ^ m)} := Ideal.span_singleton_pow _ m
    obtain ⟨W, a, u, hW, hpW, hWj, ha, hu, hane, hueq, hupow, huzero⟩ :=
      exists_local_defining_root_of_pointIdeal_pow f (C.coord j) (C.domain j)
        (C.isOpen j) hfj (C.holomorphic j) p hpj m hm hpoint
    refine ⟨W, u, hW, hu, hpW, hWj.trans (C.subordinate j), ?_, ?_, hupow⟩
    · intro x hx
      exact (huzero x).trans (C.zero_iff j x (hWj hx))
    · intro q hq
      calc
        Ideal.span {scalarPointGerm W hW u hu q hq.2} =
            Ideal.span {(scalarPointGerm W hW (C.coord j)
              ((C.holomorphic j).mono hWj) q hq.2)} :=
          pointIdeal_mul_nonvanishing W hW a (C.coord j) u ha
            ((C.holomorphic j).mono hWj) hu (fun x _ => hueq x) q hq.2 (hane q)
        _ = Ideal.span {(scalarPointGerm (C.domain j) (C.isOpen j) (C.coord j)
              (C.holomorphic j) q (hWj hq.2))} := by
          rw [scalarPointGerm_restrict (C.domain j) W (C.isOpen j) hW hWj
            (C.coord j) (C.holomorphic j) q hq.2]
        _ = centerStalkIdeal 𝓘(ℂ, E) Z q := C.generates j q ⟨hq.1, hWj hq.2⟩
  choose W u hW hu hpW hWΩ hzero hgen hpower using hlocal
  have hcover : Z ⊆ ⋃ p : Z, W p := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, hpW ⟨p, hp⟩⟩
  obtain ⟨t, ht⟩ := hcompact.elim_finite_subcover W hW hcover
  let D : ScalarDefiningCover E X (↥t) Z Ω := {
    ambient_isOpen := C.ambient_isOpen
    domain := fun j => W j.val
    isOpen := fun j => hW j.val
    subordinate := fun j => hWΩ j.val
    covers := by
      intro p hp
      obtain ⟨q, hqt, hpq⟩ := mem_iUnion₂.mp (ht hp)
      exact mem_iUnion.mpr ⟨⟨q, hqt⟩, hpq⟩
    coord := fun j => u j.val
    holomorphic := fun j => hu j.val
    zero_iff := fun j => hzero j.val
    generates := fun j => hgen j.val
  }
  exact ⟨t, D.exists_rootAtlas_of_powers hthin f m hm (fun j => hpower j.val)⟩


/-- Conversely, the powers in a root atlas recover the actual point-ideal
multiplicity. This uses ideal generation, not just equality of zero sets. -/
public theorem RootAtlas.principalIdeal_eq_center_pow
    {f : X → ℂ} {m : ℕ} (A : RootAtlas E X J Z Ω f m)
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f Ω)
    (p : X) (hp : p ∈ Z) :
    Ideal.span {(scalarPointGerm Ω A.ambient_isOpen f hf p
      (A.toScalarDefiningCover.center_subset_ambient hp))} =
      centerStalkIdeal 𝓘(ℂ, E) Z p ^ m := by
  obtain ⟨j, hpj⟩ := mem_iUnion.mp (A.covers hp)
  have hg : scalarPointGerm Ω A.ambient_isOpen f hf p
      (A.toScalarDefiningCover.center_subset_ambient hp) =
      scalarPointGerm (A.domain j) (A.isOpen j) (A.coord j) (A.holomorphic j) p hpj ^ m := by
    rw [← scalarPointGerm_pow]
    apply scalarPointGerm_eq_of_eventuallyEq
    filter_upwards [(A.isOpen j).mem_nhds hpj] with x hx
    exact (A.power_eq j x hx).symm
  rw [hg, ← Ideal.span_singleton_pow, A.generates j p ⟨hp, hpj⟩]

/-- An equivalence at the actual point-ideal level. This is deliberately
not the printed Proposition 3.11: no prescribed flat-frame comparison,
proper-map condition, or analytic-divisor identification is folded into it.
The backwards direction needs no thinness or compactness, but they are
needed here for the finite forward construction. -/
public theorem ScalarDefiningCover.pointIdeals_iff_finite_rootAtlas
    (C : ScalarDefiningCover E X J Z Ω)
    (hcompact : IsCompact Z) (hthin : interior Z = ∅)
    (f : X → ℂ) (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f Ω)
    (m : ℕ) (hm : 0 < m) :
    (∀ p (hp : p ∈ Z),
      Ideal.span {(scalarPointGerm Ω C.ambient_isOpen f hf p
        (C.center_subset_ambient hp))} = centerStalkIdeal 𝓘(ℂ, E) Z p ^ m) ↔
    ∃ t : Finset Z, Nonempty (RootAtlas E X (↥t) Z Ω f m) := by
  constructor
  · exact C.exists_finite_rootAtlas_of_pointIdeals hcompact hthin f hf m hm
  · rintro ⟨t, ⟨A⟩⟩ p hp
    exact A.principalIdeal_eq_center_pow hf p hp

end

end Ueda.Main
