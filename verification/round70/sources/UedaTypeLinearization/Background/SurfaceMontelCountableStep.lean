module
public import UedaTypeLinearization.Background.SurfaceMontelCompactStep

/-! A common subsequence for countably many prescribed compact subsets.
The compactness is the proved Ascoli compactness, and selection takes place
in a countable product. Full C11 still requires a global holomorphic limit. -/

@[expose] public section
open Set Filter Metric
open scoped Topology Manifold ContDiff BoundedContinuousFunction
namespace Ueda
noncomputable section

theorem countable_compact_bounded_equicontinuous_subsequence
    {J : Type*} [Countable J] {K : J → Type*}
    [∀ j, TopologicalSpace (K j)] [∀ j, CompactSpace (K j)]
    (F : ℕ → ∀ j, K j →ᵇ ℂ) (M : ℝ)
    (hb : ∀ n j x, ‖F n j x‖ ≤ M)
    (hequi : ∀ j, Equicontinuous (fun n => (F n j : K j → ℂ))) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ a : ∀ j, K j →ᵇ ℂ,
      ∀ j ε, 0 < ε → ∀ᶠ n in atTop, ∀ x : K j, ‖F (s n) j x - a j x‖ ≤ ε := by
  have hcompact (j : J) : IsCompact (closure (range (fun n => F n j))) := by
    apply BoundedContinuousFunction.arzela_ascoli
      (closedBall (0 : ℂ) M) (isCompact_closedBall _ _)
    · intro a x ha
      obtain ⟨n, rfl⟩ := ha
      simpa only [mem_closedBall, dist_zero_right] using hb n j x
    · intro x
      rw [Metric.equicontinuousAt_iff_right]
      intro ε hε
      filter_upwards [Metric.equicontinuousAt_iff_right.mp (hequi j x) ε hε] with y hy
      intro a
      obtain ⟨n, hn⟩ := a.property
      simpa only [← hn] using hy n
  have hprod := isCompact_pi_infinite hcompact
  obtain ⟨a, _, s, hs, hlim⟩ := hprod.tendsto_subseq
    (x := F) (fun n j => subset_closure (mem_range_self n))
  refine ⟨s, hs, a, ?_⟩
  intro j ε hε
  have hj := (continuous_apply j).continuousAt.tendsto.comp hlim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hj ε hε
  filter_upwards [eventually_ge_atTop N] with n hn
  intro x
  simpa only [dist_eq_norm, Function.comp_apply] using
    (BoundedContinuousFunction.dist_coe_le_dist x).trans (hN n hn).le

variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

theorem bounded_surface_holomorphic_countable_compact_subsequence
    {J : Type} [Countable J] (V : J → Set X) (hV : ∀ j, IsOpen (V j))
    (f : ℕ → J → X → ℂ)
    (hf : ∀ n j, ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ (f n j) (V j))
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ n j x, x ∈ V j → ‖f n j x‖ ≤ M)
    (K : J → Set X) (hK : ∀ j, IsCompact (K j)) (hKV : ∀ j, K j ⊆ V j) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ a : ∀ j, K j → ℂ,
      (∀ j, Continuous (a j)) ∧ ∀ j ε, 0 < ε →
        ∀ᶠ n in atTop, ∀ x : K j, ‖f (s n) j x - a j x‖ ≤ ε := by
  let : ∀ j, CompactSpace ↥(K j) := fun j => isCompact_iff_compactSpace.mp (hK j)
  let F : ℕ → ∀ j, K j →ᵇ ℂ := fun n j => BoundedContinuousFunction.mkOfCompact
    ⟨fun x => f n j x, ((hf n j).continuousOn.mono (hKV j)).domRestrict⟩
  have hF_apply (n : ℕ) (j : J) (x : K j) : F n j x = f n j x := by
    simp only [F, BoundedContinuousFunction.mkOfCompact_apply]
    rfl
  have hbound : ∀ n j x, ‖F n j x‖ ≤ M := by
    intro n j x
    simpa only [hF_apply] using hb n j x (hKV j x.property)
  have hequi : ∀ j, Equicontinuous (fun n => (F n j : K j → ℂ)) := by
    intro j x
    have he := bounded_surface_holomorphic_equicontinuousAt (V j) (hV j)
      (fun n => f n j) (fun n => hf n j) M hM (fun n z hz => hb n j z hz) (hKV j x.property)
    rw [Metric.equicontinuousAt_iff_right] at he ⊢
    intro ε hε
    have ht := continuous_subtypeVal.continuousAt.tendsto.eventually (he ε hε)
    simpa only [hF_apply] using ht
  obtain ⟨s, hs, a, ha⟩ := countable_compact_bounded_equicontinuous_subsequence F M hbound hequi
  refine ⟨s, hs, fun j => a j, fun j => (a j).continuous, ?_⟩
  intro j ε hε
  simpa only [hF_apply] using ha j ε hε

end
end Ueda
