module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic

@[expose] public section
open Set Metric
namespace Ueda.UedaEstimate
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {Y J : Type} [TopologicalSpace Y] [CompactSpace Y]
  (V : J → Set Y)

/-- Bounded overlap differences force every continuous cochain on a compact
space to be bounded, even when the individual open sets are not compact. -/
theorem cochain_bounded (hV : ∀ j, IsOpen (V j)) (hcover : ∀ y, ∃ j, y ∈ V j)
    (a : J → Y → ℂ) (ha : ∀ j, ContinuousOn (a j) (V j)) (B : ℝ) (hB : 0 ≤ B)
    (hδ : ∀ j k x, x ∈ V j → x ∈ V k → ‖a j x‖ ≤ ‖a k x‖ + B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j x, x ∈ V j → ‖a j x‖ ≤ M := by
  classical
  choose j hj using hcover
  let W (y : Y) := V (j y) ∩ (a (j y)) ⁻¹' ball (a (j y) y) 1
  have hW (y : Y) : IsOpen (W y) :=
    (ha _).isOpen_inter_preimage (hV _) isOpen_ball
  have hy (y : Y) : y ∈ W y := ⟨hj y, mem_ball_self (by norm_num)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W hW
    (by intro y _; exact mem_iUnion.mpr ⟨y, hy y⟩)
  let M : ℝ := B + ∑ y ∈ s, (‖a (j y) y‖ + 1)
  refine ⟨M, add_nonneg hB (Finset.sum_nonneg (fun y _ => by positivity)), ?_⟩
  intro k x hx
  obtain ⟨y, hys, hxy⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  have hn : ‖a (j y) x‖ ≤ ‖a (j y) y‖ + 1 := by
    have hnorm := norm_sub_norm_le (a (j y) x) (a (j y) y)
    have hdist : ‖a (j y) x - a (j y) y‖ < 1 := by
      simpa only [mem_preimage, mem_ball, dist_eq_norm] using hxy.2
    linarith
  have hsum : ‖a (j y) y‖ + 1 ≤ ∑ z ∈ s, (‖a (j z) z‖ + 1) :=
    Finset.single_le_sum (f := fun z => ‖a (j z) z‖ + 1) (fun z _ => by positivity) hys
  have hh := hδ k (j y) x hx hxy.1
  dsimp [M]
  linarith

theorem cochain_sup [Nonempty Y] (hV : ∀ j, IsOpen (V j))
    (hcover : ∀ y, ∃ j, y ∈ V j) (a : J → Y → ℂ)
    (ha : ∀ j, ContinuousOn (a j) (V j)) (B : ℝ) (hB : 0 ≤ B)
    (hδ : ∀ j k x, x ∈ V j → x ∈ V k → ‖a j x‖ ≤ ‖a k x‖ + B) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ j x, x ∈ V j → ‖a j x‖ ≤ M) ∧
      ∀ e : ℝ, 0 < e → ∃ j x, x ∈ V j ∧ M - e < ‖a j x‖ := by
  obtain ⟨K, _, hK⟩ := cochain_bounded V hV hcover a ha B hB hδ
  let S : Set ℝ := {r | ∃ j x, x ∈ V j ∧ ‖a j x‖ = r}
  let y : Y := Classical.choice inferInstance
  obtain ⟨i, hi⟩ := hcover y
  have hSne : S.Nonempty := ⟨‖a i y‖, i, y, hi, rfl⟩
  have hSb : BddAbove S := ⟨K, by rintro r ⟨j, x, hx, rfl⟩; exact hK j x hx⟩
  have hupper (j : J) (x : Y) (hx : x ∈ V j) : ‖a j x‖ ≤ sSup S :=
    le_csSup hSb ⟨j, x, hx, rfl⟩
  refine ⟨sSup S, (norm_nonneg _).trans (hupper i y hi), hupper, ?_⟩
  intro e he
  by_contra hn
  push Not at hn
  have hh : sSup S ≤ sSup S - e := csSup_le hSne (by
    rintro r ⟨j, x, hx, rfl⟩
    exact hn j x hx)
  linarith

end
end Ueda.UedaEstimate
