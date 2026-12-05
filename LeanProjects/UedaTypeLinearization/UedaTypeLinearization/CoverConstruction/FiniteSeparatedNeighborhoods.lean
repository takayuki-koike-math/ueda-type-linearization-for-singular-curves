module

public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

/-!
# Finite neighborhood choices used before the singular-patch construction

Round12: NEW, NOT COMPILED at delivery. No additional classical background.
These are topological/numerical lemmas, not the existence of a Conditions I--V
cover. In particular a finite specified set is an INPUT, not a proof that an
analytic curve has finitely many singularities.
-/

@[expose] public section

open Set Filter
open scoped Topology BigOperators

namespace Ueda.Cover

noncomputable section

/-- Separate finitely many distinct points inside prescribed open neighborhoods.
The finite index type may be empty. -/
theorem exists_disjoint_open_subneighborhoods
    {X J : Type*} [TopologicalSpace X] [T2Space X] [Fintype J]
    (p : J → X) (hp : Function.Injective p) (O : J → Set X)
    (hO : ∀ j, IsOpen (O j)) (hpO : ∀ j, p j ∈ O j) :
    ∃ U : J → Set X, (∀ j, IsOpen (U j) ∧ p j ∈ U j ∧ U j ⊆ O j) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) := by
  obtain ⟨V, hV, hdis⟩ := (Set.finite_range p).t2_separation
  refine ⟨fun j => V (p j) ∩ O j, ?_, ?_⟩
  · intro j
    exact ⟨(hV (p j)).2.inter (hO j), ⟨(hV (p j)).1, hpO j⟩,
      inter_subset_right⟩
  · intro i j hij
    exact (hdis (mem_range_self i) (mem_range_self j)
      (fun he => hij (hp he))).mono inter_subset_left inter_subset_left

/-- Shrink once more before any analytic construction. The closures of the
inner containers are disjoint and stay in the original prescribed domains.
No subsequent shrinking of an already constructed extension is used. -/
theorem exists_disjoint_open_containers
    {X J : Type*} [TopologicalSpace X] [T2Space X] [RegularSpace X] [Fintype J]
    (p : J → X) (hp : Function.Injective p) (O : J → Set X)
    (hO : ∀ j, IsOpen (O j)) (hpO : ∀ j, p j ∈ O j) :
    ∃ U : J → Set X, (∀ j, IsOpen (U j) ∧ p j ∈ U j ∧ closure (U j) ⊆ O j) ∧
      Pairwise (fun i j => Disjoint (closure (U i)) (closure (U j))) := by
  classical
  obtain ⟨V, hV, hdis⟩ := exists_disjoint_open_subneighborhoods p hp O hO hpO
  have hsmall (j : J) : ∃ U : Set X, IsOpen U ∧ p j ∈ U ∧ closure U ⊆ V j := by
    obtain ⟨U, ⟨hpU, hU⟩, hcl⟩ := (hasBasis_opens_closure (p j)).mem_iff.mp
      ((hV j).1.mem_nhds (hV j).2.1)
    exact ⟨U, hU, hpU, hcl⟩
  choose U hopen hmem hcl using hsmall
  refine ⟨U, fun j => ⟨hopen j, hmem j, (hcl j).trans (hV j).2.2⟩, ?_⟩
  intro i j hij
  exact (hdis hij).mono (hcl i) (hcl j)

/-- A finite collection of nonnegative operator bounds has a single bound
at least one. The empty-family case gives D=1, not an undefined maximum. -/
theorem exists_common_bound_ge_one {J : Type*} [Fintype J]
    (d : J → ℝ) (hd : ∀ j, 0 ≤ d j) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ j, d j ≤ D := by
  classical
  refine ⟨1 + ∑ j, d j, ?_, ?_⟩
  · have hsum : 0 ≤ ∑ j, d j := Finset.sum_nonneg (fun j _ => hd j)
    linarith
  · intro j
    have hj : d j ≤ ∑ i, d i := Finset.single_le_sum (fun i _ => hd i) (Finset.mem_univ j)
    linarith

/-- A strict positive common width, including the empty index type. -/
theorem exists_common_positive_width {J : Type*} [Fintype J]
    (r : J → ℝ) (hr : ∀ j, 0 < r j) :
    ∃ η : ℝ, 0 < η ∧ ∀ j, η < r j := by
  classical
  have aux (t : Finset J) : ∃ η : ℝ, 0 < η ∧ ∀ j ∈ t, η < r j := by
    induction t using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert i t hi ih =>
        obtain ⟨η, hη, hbound⟩ := ih
        refine ⟨min (r i / 2) η, lt_min (half_pos (hr i)) hη, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with hji | hjt
        · subst j
          exact (min_le_left _ _).trans_lt (half_lt_self (hr i))
        · exact (min_le_right _ _).trans_lt (hbound j hjt)
  obtain ⟨η, hη, hbound⟩ := aux Finset.univ
  exact ⟨η, hη, fun j => hbound j (Finset.mem_univ j)⟩

/-- The part of a compact center outside open inner neighborhoods is compact. -/
theorem isCompact_outside_inner {X J : Type*} [TopologicalSpace X]
    {C : Set X} (hC : IsCompact C) (U : J → Set X) (hU : ∀ j, IsOpen (U j)) :
    IsCompact (C \ ⋃ j, U j) :=
  hC.diff (isOpen_iUnion hU)

/-- The outside part contains none of the specified centers. This is the exact
set-theoretic input used later to put it in the regular locus; no theorem on
analytic singular loci is silently invoked here. -/
theorem outside_inner_avoids_centers {X J : Type*} {C : Set X}
    (p : J → X) (U : J → Set X) (hpU : ∀ j, p j ∈ U j) :
    Disjoint (C \ ⋃ j, U j) (Set.range p) := by
  apply Set.disjoint_left.mpr
  intro x hx hxp
  rcases hxp with ⟨j, rfl⟩
  exact hx.2 (mem_iUnion.mpr ⟨j, hpU j⟩)

end
end Ueda.Cover
