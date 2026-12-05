module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

/-!
# The finite uniform-width step of Lemma 4.5

UNCOMPILED / opt-in Round5 module.

This proves the finite-subcover/common-positive-width step, with no assumption
of a global inverse branch. Individual inverse branches must still be supplied
by the holomorphic inverse function theorem in the geometric application.
It does not construct them, prove their Jacobians invertible, or prove Prop.5.1.
-/

@[expose] public section

open Set Metric

namespace Ueda.Extension

noncomputable section

/-- Strictly positive widths in a finite family have a strictly positive
common smaller width. Empty families are allowed. -/
theorem exists_positive_lt_finite_widths {ι : Type*} (t : Finset ι)
    (w : ι → ℝ) (hw : ∀ i ∈ t, 0 < w i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ t, ε < w i := by
  classical
  revert hw
  induction t using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨1, zero_lt_one, by simp⟩
  | @insert i t hi ih =>
    intro hw
    obtain ⟨ε, hε, hεw⟩ := ih (fun j hj => hw j (Finset.mem_insert_of_mem hj))
    have hwi : 0 < w i := hw i (Finset.mem_insert_self i t)
    have hmin : 0 < min (w i) ε := lt_min hwi hε
    refine ⟨min (w i) ε / 2, half_pos hmin, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact (half_lt_self hmin).trans_le (min_le_left _ _)
    · exact ((half_lt_self hmin).trans_le (min_le_right _ _)).trans (hεw j hj)

/-- A compact centre is covered by finitely many of the given local branches,
all of whose transverse widths exceed one common strictly positive number. -/
theorem exists_finite_subcover_with_width {X ι : Type*} [TopologicalSpace X]
    (K : Set X) (hK : IsCompact K) (V : ι → Set X)
    (hV : ∀ i, IsOpen (V i)) (hcover : K ⊆ ⋃ i, V i)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ (t : Finset ι) (ε : ℝ), 0 < ε ∧ K ⊆ ⋃ i ∈ t, V i ∧
      ∀ i ∈ t, ε < w i := by
  classical
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V hV hcover
  obtain ⟨ε, hε, hbound⟩ := exists_positive_lt_finite_widths t w (fun i _ => hw i)
  exact ⟨t, ε, hε, ht, hbound⟩

/-- A closed transverse disc fits inside an open branch domain when its
radius is strictly smaller. The base is unchanged. -/
theorem mapsTo_closed_transverse_disc {X : Type*} (g : ℂ × ℂ → X)
    (B : Set ℂ) (Ω : Set X) {η w : ℝ} (hηw : η < w)
    (hg : MapsTo g (B ×ˢ ball (0 : ℂ) w) Ω) :
    MapsTo g (B ×ˢ closedBall (0 : ℂ) η) Ω := by
  intro z hz
  exact hg ⟨hz.1, closedBall_subset_ball hηw hz.2⟩

/-- The same finite choice also preserves the domain inclusion of EACH local
inverse branch. There is no assertion that these inverses glue to one branch. -/
theorem exists_finite_subcover_with_closed_transverse_domains
    {X ι : Type*} [TopologicalSpace X]
    (K : Set X) (hK : IsCompact K) (V : ι → Set X)
    (hV : ∀ i, IsOpen (V i)) (hcover : K ⊆ ⋃ i, V i)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (B : ι → Set ℂ) (Ω : ι → Set X) (g : ι → ℂ × ℂ → X)
    (hg : ∀ i, MapsTo (g i) (B i ×ˢ ball (0 : ℂ) (w i)) (Ω i)) :
    ∃ (t : Finset ι) (η : ℝ), 0 < η ∧ K ⊆ ⋃ i ∈ t, V i ∧
      ∀ i ∈ t, MapsTo (g i) (B i ×ˢ closedBall (0 : ℂ) η) (Ω i) := by
  obtain ⟨t, η, hη, hcov, hbound⟩ :=
    exists_finite_subcover_with_width K hK V hV hcover w hw
  exact ⟨t, η, hη, hcov, fun i hi =>
    mapsTo_closed_transverse_disc (g i) (B i) (Ω i) (hbound i hi) (hg i)⟩

end
end Ueda.Extension
