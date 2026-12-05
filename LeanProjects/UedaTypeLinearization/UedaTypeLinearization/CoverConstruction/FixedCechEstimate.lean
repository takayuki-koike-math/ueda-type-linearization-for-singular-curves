module

public import UedaTypeLinearization.CoverConstruction.CechCompactness
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Fixed-bundle Cech estimates by the normal-family contradiction.
The infimum of primitive bounds is constructed here. Neither a Cech
estimate nor a closed-range theorem about this Cech operator is assumed. -/

@[expose] public section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X J : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  {C : Set X} {V : J → Set X} {τ : J → J → X → ℂ}

def primitiveRadii (C : Set X) (V : J → Set X) (τ g : J → J → X → ℂ) : Set ℝ :=
  {R | 0 ≤ R ∧ ∃ a, FunctionCechPrimitive (E := ℂ × ℂ) C V τ g a ∧ ScalarCechBound C V a R}

theorem zero_primitive_of_zero_bound (g : J → J → X → ℂ)
    (hg : ∀ j k x, x ∈ C ∩ V j → x ∈ C ∩ V k → ‖g j k x‖ ≤ 0) :
    FunctionCechPrimitive (E := ℂ × ℂ) C V τ g (fun _ _ => 0) := by
  refine ⟨?_, ?_⟩
  · intro j x hx
    exact ⟨Set.univ, isOpen_univ, mem_univ _, fun _ => 0, contMDiffOn_const, fun _ _ => rfl⟩
  · intro j k x hxj hxk
    simpa only [mul_zero, sub_zero] using (norm_le_zero_iff.mp (hg j k x hxj hxk)).symm

/-- Failure of a bound produces normalized cochains of size at most 2,
vanishing coboundaries, but no primitive of size at most 1/2. -/
theorem normalized_bad_primitive (Q : CompactCoverCore C V)
    (hunit : ∀ j k x, x ∈ C ∩ V j → x ∈ C ∩ V k → ‖τ j k x‖ = 1)
    (n : ℕ) (hfail : ¬ FunctionCechEstimate (E := ℂ × ℂ) C V τ ((n : ℝ) + 1)) :
    ∃ (g : J → J → X → ℂ) (a : J → X → ℂ),
      FunctionCechPrimitive (E := ℂ × ℂ) C V τ g a ∧ ScalarCechBound C V a 2 ∧
      (∀ j k x, x ∈ C ∩ V j → x ∈ C ∩ V k → ‖g j k x‖ ≤ 1 / ((n : ℝ) + 1)) ∧
      ¬ ∃ b, FunctionCechPrimitive (E := ℂ × ℂ) C V τ g b ∧ ScalarCechBound C V b (1 / 2) := by
  classical
  simp only [FunctionCechEstimate, not_forall, not_imp] at hfail
  obtain ⟨g, B, hB, hg, hcg, hbad⟩ := hfail
  have hBp : 0 < B := by
    by_contra hn
    have he : B = 0 := le_antisymm (not_lt.mp hn) hB
    subst B
    exact hbad ⟨fun _ _ => 0, zero_primitive_of_zero_bound g hg, by intros; simp⟩
  let S := primitiveRadii C V τ g
  have hS : S.Nonempty := by
    obtain ⟨a, ha⟩ := hcg
    obtain ⟨M, hM, hn⟩ := Q.bounded_primitive τ hunit g B hB hg a ha
    exact ⟨M, hM, a, ha, hn⟩
  have hbelow : BddBelow S := ⟨0, fun _ h => h.1⟩
  let r : ℝ := sInf S
  have hlow : ((n : ℝ) + 1) * B ≤ r := by
    apply le_csInf hS
    intro R hR
    obtain ⟨_, a, ha, hn⟩ := hR
    by_contra h
    exact hbad ⟨a, ha, fun j x hx => (hn j x hx).trans (not_le.mp h).le⟩
  have hlambda : 0 < (n : ℝ) + 1 := by positivity
  have hr : 0 < r := lt_of_lt_of_le (mul_pos hlambda hBp) hlow
  obtain ⟨R, hRS, hR⟩ := exists_lt_of_csInf_lt hS (show sInf S < 2 * r by dsimp [r]; linarith)
  obtain ⟨_, a, ha, hn⟩ := hRS
  let z : ℂ := (r : ℂ)⁻¹
  have hz : ‖z‖ = r⁻¹ := by simp [z, Complex.norm_real, abs_of_pos hr]
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  let g' := fun j k x => z * g j k x
  let a' := fun j x => z * a j x
  refine ⟨g', a', ha.const_mul z, ?_, ?_, ?_⟩
  · intro j x hx
    change ‖z * a j x‖ ≤ 2
    rw [norm_mul, hz]
    calc
      r⁻¹ * ‖a j x‖ ≤ r⁻¹ * R := mul_le_mul_of_nonneg_left (hn j x hx) (inv_nonneg.mpr hr.le)
      _ ≤ r⁻¹ * (2 * r) := mul_le_mul_of_nonneg_left hR.le (inv_nonneg.mpr hr.le)
      _ = 2 := by field_simp
  · intro j k x hxj hxk
    change ‖z * g j k x‖ ≤ _
    rw [norm_mul, hz]
    calc
      r⁻¹ * ‖g j k x‖ ≤ r⁻¹ * B := mul_le_mul_of_nonneg_left (hg j k x hxj hxk) (inv_nonneg.mpr hr.le)
      _ = B / r := by ring
      _ ≤ 1 / ((n : ℝ) + 1) := (div_le_div_iff₀ hr hlambda).mpr (by nlinarith [hlow])
  · rintro ⟨b, hb, hbN⟩
    have he : (fun j k x => (r : ℂ) * g' j k x) = g := by
      funext j k x
      change (r : ℂ) * ((r : ℂ)⁻¹ * g j k x) = g j k x
      rw [← mul_assoc, mul_inv_cancel₀ hrC, one_mul]
    have hp := hb.const_mul (r : ℂ)
    rw [he] at hp
    have hsmall : r / 2 ∈ S := by
      refine ⟨by positivity, _, hp, ?_⟩
      intro j x hx
      change ‖(r : ℂ) * b j x‖ ≤ r / 2
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      calc
        r * ‖b j x‖ ≤ r * (1 / 2) := mul_le_mul_of_nonneg_left (hbN j x hx) hr.le
        _ = r / 2 := by ring
    have hh : r ≤ r / 2 := csInf_le hbelow hsmall
    linarith

theorem fixed_cech_estimate_of_montel
    (Q : CompactCoverCore C V) (hMontel : CoverMontel C V)
    (hunit : ∀ j k x, x ∈ C ∩ V j → x ∈ C ∩ V k → ‖τ j k x‖ = 1) :
    ∃ K : ℝ, 0 < K ∧ FunctionCechEstimate (E := ℂ × ℂ) C V τ K := by
  classical
  by_contra h
  have hf : ∀ n : ℕ, ¬ FunctionCechEstimate (E := ℂ × ℂ) C V τ ((n : ℝ) + 1) := by
    intro n hn
    exact h ⟨_, by positivity, hn⟩
  choose g a ha hbound hg hbad using fun n => normalized_bad_primitive Q hunit n (hf n)
  obtain ⟨s, hs, b, hb, hlim⟩ := hMontel a (fun n => (ha n).1) 2 (by norm_num) hbound
  have hpoint : ∀ j x, x ∈ C ∩ V j →
      Tendsto (fun n => a (s n) j x) atTop (𝓝 (b j x)) := by
    intro j x hx
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hlim j {x} isCompact_singleton (singleton_subset_iff.mpr hx) (ε / 2) (by positivity)] with n hn
    rw [dist_eq_norm]
    exact (hn x (mem_singleton x)).trans_lt (half_lt_self hε)
  have hsmall : Tendsto (fun n => 1 / ((s n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hs.tendsto_atTop
  have hbδ : ∀ j k x, x ∈ C ∩ V j → x ∈ C ∩ V k → scalarCoboundary τ b j k x = 0 := by
    intro j k x hxj hxk
    have ht : Tendsto (fun n => g (s n) j k x) atTop (𝓝 (scalarCoboundary τ b j k x)) := by
      have ht := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => τ j k x) atTop
        (𝓝 (τ j k x))).mul (hpoint k x hxk)).sub (hpoint j x hxj)
      have he : (fun n => τ j k x * a (s n) k x - a (s n) j x) =
          (fun n => g (s n) j k x) := funext (fun n => (ha (s n)).2 j k x hxj hxk)
      rw [he] at ht
      exact ht
    have ht0 : Tendsto (fun n => ‖g (s n) j k x‖) atTop (𝓝 (0 : ℝ)) :=
      squeeze_zero (fun _ => norm_nonneg _) (fun n => hg (s n) j k x hxj hxk) hsmall
    exact norm_eq_zero.mp (tendsto_nhds_unique ht.norm ht0)
  have hcore : ∀ᶠ n in atTop, ∀ i : Q.Index, ∀ x ∈ Q.domain i,
      ‖a (s n) (Q.source i) x - b (Q.source i) x‖ ≤ (1 / 4 : ℝ) := by
    apply Filter.eventually_all.mpr
    intro i
    exact hlim (Q.source i) (Q.domain i) (Q.compact i) (Q.subset i) _ (by norm_num)
  have hsmall4 : ∀ᶠ n in atTop, 1 / ((s n : ℝ) + 1) < (1 / 4 : ℝ) :=
    (tendsto_order.mp hsmall).2 _ (by norm_num)
  obtain ⟨n, hn, hnsmall⟩ := (hcore.and hsmall4).exists
  let c : J → X → ℂ := fun j x => a (s n) j x - b j x
  have hc : FunctionCechPrimitive (E := ℂ × ℂ) C V τ (g (s n)) c := by
    refine ⟨fun j => locallyHolomorphic_sub ((ha (s n)).1 j) (hb j), ?_⟩
    intro j k x hxj hxk
    change τ j k x * (a (s n) k x - b k x) - (a (s n) j x - b j x) = _
    calc
      _ = (τ j k x * a (s n) k x - a (s n) j x) - scalarCoboundary τ b j k x := by
        dsimp [scalarCoboundary]; ring
      _ = g (s n) j k x := by rw [(ha (s n)).2 j k x hxj hxk, hbδ j k x hxj hxk, sub_zero]
  apply hbad (s n)
  refine ⟨c, hc, ?_⟩
  have hn' := Q.extend_bound τ hunit c (1 / 4) (1 / 4) hn (by
    intro j k x hxj hxk
    change ‖τ j k x * c k x - c j x‖ ≤ _
    rw [hc.2 j k x hxj hxk]
    exact (hg (s n) j k x hxj hxk).trans hnsmall.le)
  norm_num at hn'
  exact hn'

end
end Ueda
