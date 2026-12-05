module

public import UedaTypeLinearization.CoverConstruction.FiniteSeparatedNeighborhoods
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Tactic

/-!
# Preserve intersections while shrinking the regular center discs

Round13: new proof scripts, NOT COMPILED in the delivery environment.
No background proposition is added. A finite witness is chosen in EVERY
nonempty ordered double intersection (including the diagonal). Each endpoint
keeps witnesses from both orders. Thus no symmetry convention or nonempty
ambient type is needed. The marked singular centers are left exactly unchanged.

This module does not manufacture product charts or prove that the designated
singular centers are the analytic singular locus. Its disc presentations are
explicit input; all radii and the preservation of intersections are outputs.
-/

@[expose] public section

open Set Metric
open scoped Topology

namespace Ueda.Cover

noncomputable section

variable {X J : Type*} [Fintype J]

/-- Only actual nonempty intersections contribute an index. Empty covers work. -/
abbrev NonemptyOverlap (U : J → Set X) := {ij : J × J // (U ij.1 ∩ U ij.2).Nonempty}

/-- A point already present in the chosen nonempty intersection. -/
def overlapWitness (U : J → Set X) (q : NonemptyOverlap U) : X :=
  q.property.choose

theorem overlapWitness_mem (U : J → Set X) (q : NonemptyOverlap U) :
    overlapWitness U q ∈ U q.val.1 ∩ U q.val.2 := q.property.choose_spec

/-- Keep the same witness in BOTH endpoints, even if the reverse ordered pair
has selected a different point. No assertion of a symmetric choice is needed. -/
def overlapWitnesses (U : J → Set X) (i : J) : Finset X := by
  classical
  exact ((Finset.univ : Finset (NonemptyOverlap U)).filter
    (fun q => q.val.1 = i ∨ q.val.2 = i)).image (overlapWitness U)

theorem overlapWitnesses_subset (U : J → Set X) (i : J) :
    (↑(overlapWitnesses U i) : Set X) ⊆ U i := by
  classical
  intro x hx
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
  have hqi := (Finset.mem_filter.mp hq).2
  rcases hqi with hqi | hqi
  · simpa only [hqi] using (overlapWitness_mem U q).1
  · simpa only [hqi] using (overlapWitness_mem U q).2

theorem overlapWitness_mem_both (U : J → Set X) (i j : J)
    (h : (U i ∩ U j).Nonempty) :
    ∃ x, x ∈ overlapWitnesses U i ∧ x ∈ overlapWitnesses U j := by
  classical
  let q : NonemptyOverlap U := ⟨(i,j), h⟩
  refine ⟨overlapWitness U q, ?_, ?_⟩
  · apply Finset.mem_image.mpr
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩, rfl⟩
  · apply Finset.mem_image.mpr
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩, rfl⟩

/-- Retaining a finite set of witnesses suffices; a generic shrinking theorem
which discards these points would not suffice. -/
theorem intersection_nonempty_iff_of_witnesses (U V : J → Set X)
    (hsub : ∀ i, V i ⊆ U i)
    (hkeep : ∀ i, (↑(overlapWitnesses U i) : Set X) ⊆ V i) (i j : J) :
    (V i ∩ V j).Nonempty ↔ (U i ∩ U j).Nonempty := by
  constructor
  · rintro ⟨x, hxi, hxj⟩
    exact ⟨x, hsub i hxi, hsub j hxj⟩
  · intro h
    obtain ⟨x, hxi, hxj⟩ := overlapWitness_mem_both U i j h
    exact ⟨x, hkeep i hxi, hkeep j hxj⟩

/-- A finite set of base points and a given smaller disc fit strictly inside
one larger concentric disc, still strictly inside the provisional one. -/
theorem exists_disc_radius_containing_finset (W : Finset ℂ) (c : ℂ)
    (lower R : ℝ) (hlower : lower < R)
    (hW : ∀ z ∈ W, dist z c < R) :
    ∃ r : ℝ, lower < r ∧ r < R ∧ ∀ z ∈ W, dist z c < r := by
  classical
  have aux (W : Finset ℂ) : (∀ z ∈ W, dist z c < R) →
      ∀ lower : ℝ, lower < R →
        ∃ r : ℝ, lower < r ∧ r < R ∧ ∀ z ∈ W, dist z c < r := by
    induction W using Finset.induction_on with
    | empty =>
        intro _ lower hlower
        exact ⟨(lower + R) / 2, by linarith, by linarith, by simp⟩
    | @insert z W hz ih =>
        intro hW lower hlower
        have hzR := hW z (Finset.mem_insert_self _ _)
        have hWR : ∀ w ∈ W, dist w c < R := fun w hw =>
          hW w (Finset.mem_insert_of_mem hw)
        obtain ⟨r, hr, hrR, hWr⟩ := ih hWR (max lower (dist z c)) (max_lt hlower hzR)
        refine ⟨r, (le_max_left _ _).trans_lt hr, hrR, ?_⟩
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact (le_max_right _ _).trans_lt hr
        · exact hWr w hw
  exact aux W hW lower hlower

/-- Mixed family: singular centers stay fixed, regular centers remain images
of concentric OPEN DISCS in the original parametrization. -/
def mixedDiscCenter (U : J → Set X) (fixed : J → Prop)
    (φ : J → ℂ → X) (c : J → ℂ) (r : J → ℝ) (i : J) : Set X := by
  classical
  exact if fixed i then U i else φ i '' ball (c i) (r i)

/-- Construct the two inner radii. The input only presents the provisional
regular centers by discs, with an inverse coordinate and an inner radius.
All intersections of star / center / provisional centers have identical
empty/nonempty status. Marked centers are not changed. -/
theorem exists_mixed_disc_shrinking
    (U : J → Set X) (fixed : J → Prop) (φ : J → ℂ → X) (π : J → X → ℂ)
    (c : J → ℂ) (inner outer : J → ℝ)
    (hinner : ∀ i, ¬fixed i → 0 < inner i ∧ inner i < outer i)
    (himage : ∀ i, ¬fixed i → φ i '' ball (c i) (outer i) = U i)
    (hcoord : ∀ i, ¬fixed i → ∀ x ∈ U i, π i x ∈ ball (c i) (outer i))
    (hback : ∀ i, ¬fixed i → ∀ x ∈ U i, φ i (π i x) = x) :
    ∃ rs rc : J → ℝ,
      (∀ i, ¬fixed i → inner i < rs i ∧ rs i < rc i ∧ rc i < outer i) ∧
      (∀ i, mixedDiscCenter U fixed φ c rs i ⊆ mixedDiscCenter U fixed φ c rc i) ∧
      (∀ i, mixedDiscCenter U fixed φ c rc i ⊆ U i) ∧
      (∀ i, fixed i → mixedDiscCenter U fixed φ c rs i = U i ∧
        mixedDiscCenter U fixed φ c rc i = U i) ∧
      (∀ i, ¬fixed i → φ i '' closedBall (c i) (inner i) ⊆
        mixedDiscCenter U fixed φ c rs i) ∧
      (∀ i j, (mixedDiscCenter U fixed φ c rs i ∩
        mixedDiscCenter U fixed φ c rs j).Nonempty ↔ (U i ∩ U j).Nonempty) ∧
      (∀ i j, (mixedDiscCenter U fixed φ c rc i ∩
        mixedDiscCenter U fixed φ c rc j).Nonempty ↔ (U i ∩ U j).Nonempty) := by
  classical
  have hchoose (i : J) : ∃ a b : ℝ,
      (¬fixed i → inner i < a ∧ a < b ∧ b < outer i) ∧
      (∀ x ∈ overlapWitnesses U i, ¬fixed i → dist (π i x) (c i) < a) := by
    by_cases hi : fixed i
    · exact ⟨1, 2, fun h => (h hi).elim, fun _ _ h => (h hi).elim⟩
    · obtain ⟨a, hia, hao, hWa⟩ := exists_disc_radius_containing_finset
        ((overlapWitnesses U i).image (π i)) (c i) (inner i) (outer i)
        (hinner i hi).2 (by
          intro z hz
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
          exact hcoord i hi x (overlapWitnesses_subset U i hx))
      refine ⟨a, (a + outer i) / 2, fun _ => ⟨hia, by linarith, by linarith⟩, ?_⟩
      intro x hx _
      exact hWa _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  choose rs rc hr hW using hchoose
  have hsc (i : J) : mixedDiscCenter U fixed φ c rs i ⊆
      mixedDiscCenter U fixed φ c rc i := by
    by_cases hi : fixed i
    · simp only [mixedDiscCenter, if_pos hi]; exact Subset.rfl
    · simp only [mixedDiscCenter, if_neg hi]
      exact image_mono (ball_subset_ball (hr i hi).2.1.le)
  have hcu (i : J) : mixedDiscCenter U fixed φ c rc i ⊆ U i := by
    by_cases hi : fixed i
    · simp only [mixedDiscCenter, if_pos hi]; exact Subset.rfl
    · simp only [mixedDiscCenter, if_neg hi]
      rw [← himage i hi]
      exact image_mono (ball_subset_ball (hr i hi).2.2.le)
  have hkeep (i : J) : (↑(overlapWitnesses U i) : Set X) ⊆
      mixedDiscCenter U fixed φ c rs i := by
    intro x hx
    by_cases hi : fixed i
    · simpa only [mixedDiscCenter, if_pos hi] using overlapWitnesses_subset U i hx
    · simp only [mixedDiscCenter, if_neg hi]
      exact ⟨π i x, hW i x hx hi, hback i hi x (overlapWitnesses_subset U i hx)⟩
  refine ⟨rs, rc, hr, hsc, hcu, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [mixedDiscCenter, if_pos hi, and_self]
  · intro i hi
    simp only [mixedDiscCenter, if_neg hi]
    exact image_mono (closedBall_subset_ball (hr i hi).1)
  · exact intersection_nonempty_iff_of_witnesses U _
      (fun i => (hsc i).trans (hcu i)) hkeep
  · exact intersection_nonempty_iff_of_witnesses U _ hcu
      (fun i => (hkeep i).trans (hsc i))

/-- Shrinking an image disc strictly inside a larger continuous parametrized
disc places its closure in the provisional center, and makes it compact. -/
theorem closure_image_ball_subset_and_compact
    [TopologicalSpace X] [T2Space X] (φ : ℂ → X) (c : ℂ) (r R : ℝ)
    (hrR : r < R) (hφ : ContinuousOn φ (closedBall c R)) :
    closure (φ '' ball c r) ⊆ φ '' ball c R ∧ IsCompact (closure (φ '' ball c r)) := by
  have hsmall : closedBall c r ⊆ closedBall c R := closedBall_subset_closedBall hrR.le
  have hc := (isCompact_closedBall c r).image_of_continuousOn (hφ.mono hsmall)
  have hcl : closure (φ '' ball c r) ⊆ φ '' closedBall c r :=
    closure_minimal (image_mono ball_subset_closedBall) hc.isClosed
  exact ⟨hcl.trans (image_mono (closedBall_subset_ball hrR)),
    hc.of_isClosed_subset isClosed_closure hcl⟩

/-- A cover kept inside the starred family is still a cover. -/
theorem cover_of_inner_subsets {C : Set X} (I V : J → Set X)
    (hcover : C ⊆ ⋃ i, I i) (hIV : ∀ i, I i ⊆ V i) : C ⊆ ⋃ i, V i := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
  exact mem_iUnion.mpr ⟨i, hIV i hi⟩

end
end Ueda.Cover
