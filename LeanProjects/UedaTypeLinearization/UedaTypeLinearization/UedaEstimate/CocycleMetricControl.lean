module
public import UedaTypeLinearization.Literature.ReferenceMetricUeda
public import Mathlib.Tactic

/-! Direct control of a Euclidean flat-class metric by transition values.
The local-to-global argument uses integer powers, not a further comparison
premise concerning Ueda's infimum distance. -/

@[expose] public section
open Set Filter Metric
open scoped Topology
namespace Ueda.Flat
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {Z J : Type} [TopologicalSpace Z] (V : J → Set Z)

def TransitionSmall (t : Cocycle V) (b : ℝ) : Prop :=
  ∀ j k (x : ↥(V j ∩ V k)), ‖(t.val j k x : ℂ) - 1‖ ≤ b

theorem transitionSmall_pow {t : Cocycle V} {b : ℝ}
    (h : TransitionSmall V t b) (n : ℕ) :
    TransitionSmall V (t ^ n) (n * b) := by
  intro j k x
  change ‖((t.val j k x : Circle) ^ n : Circle) - (1 : ℂ)‖ ≤ (n : ℝ) * b
  simp only [Circle.coe_pow]
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      ‖(t.val j k x : ℂ) ^ (n + 1) - 1‖ =
          ‖(t.val j k x : ℂ) ^ n * ((t.val j k x : ℂ) - 1) +
            ((t.val j k x : ℂ) ^ n - 1)‖ := by congr 1; ring
      _ ≤ ‖(t.val j k x : ℂ) ^ n * ((t.val j k x : ℂ) - 1)‖ +
          ‖(t.val j k x : ℂ) ^ n - 1‖ := norm_add_le _ _
      _ ≤ b + (n : ℝ) * b := by
        rw [norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul]
        exact add_le_add (h j k x) ih
      _ = (↑(n + 1) : ℝ) * b := by push_cast; ring

theorem continuous_classOf_metric (Q : EuclideanClassMetric V) :
    @Continuous (Cocycle V) (Class V) (cocycleTopology V)
      Q.metric.toUniformSpace.toTopologicalSpace (classOf V) := by
  exact (congrArg (fun top => @Continuous (Cocycle V) (Class V)
    (cocycleTopology V) top (classOf V)) Q.natural_topology).mpr continuous_coinduced_rng

theorem small_transitions_in_chart (Q : EuclideanClassMetric V) :
    letI := Q.metric
    ∃ e : ℝ, 0 < e ∧ ∀ t : Cocycle V, TransitionSmall V t e →
      classOf V t ∈ Q.chart.source ∧ dist 1 (classOf V t) < 1 := by
  letI := Q.metric
  by_contra hn
  push Not at hn
  have hex (n : ℕ) := hn (1 / ((n : ℝ) + 1)) (by positivity)
  choose t ht hbad using hex
  have htend : Tendsto t atTop (@nhds (Cocycle V) (cocycleTopology V) 1) := by
    change Tendsto t atTop (@nhds _ (TopologicalSpace.induced
      (fun s : Cocycle V => fun j k (x : ↥(V j ∩ V k)) => s.val j k x) _) 1)
    rw [nhds_induced, tendsto_comap_iff]
    apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_pi_nhds.mpr
    intro k
    apply tendsto_pi_nhds.mpr
    intro x
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    change dist (t n |>.val j k x) (1 : Circle) ≤ 1 / ((n : ℝ) + 1)
    change dist (t n |>.val j k x : ℂ) (1 : ℂ) ≤ 1 / ((n : ℝ) + 1)
    rw [dist_eq_norm]
    exact ht n j k x
  have hc := @Continuous.tendsto (Cocycle V) (Class V) (cocycleTopology V) _ _
    (continuous_classOf_metric V Q) (1 : Cocycle V)
  have hct : Tendsto (fun n => classOf V (t n)) atTop (𝓝 (1 : Class V)) := by
    simpa only [Function.comp_def, map_one] using hc.comp htend
  have hevent := hct.eventually (inter_mem (Q.chart.open_source.mem_nhds Q.identity_mem)
    (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1))))
  obtain ⟨n, hn⟩ := hevent.exists
  exact (not_lt_of_ge (hbad n hn.1)) (by simpa only [mem_ball, dist_comm] using hn.2)

theorem transitionSmall_zero {t : Cocycle V} (h : TransitionSmall V t 0) : t = 1 := by
  apply Subtype.ext
  funext j k
  apply LocallyConstant.ext
  intro x
  apply Circle.ext
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (h j k x) (norm_nonneg _)))

/-- A constant for all cocycles, not only ones in the identity component.
All intermediate powers stay in the Euclidean chart in the small case;
compactness treats the remaining case. -/
theorem transition_distance_bound (Q : EuclideanClassMetric V) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : Cocycle V) (b : ℝ), 0 ≤ b →
      TransitionSmall V t b → Literature.metricDistance Q (classOf V t) ≤ C * b := by
  letI := Q.metric
  letI := Q.compact
  obtain ⟨e, he, hsmall⟩ := small_transitions_in_chart V Q
  obtain ⟨R, hR, hbound⟩ := Geometry.compact_distance_bound (H := Class V)
  refine ⟨2 * (R + 1) / e, by positivity, ?_⟩
  intro t b hb ht
  change dist 1 (classOf V t) ≤ _
  by_cases hb0 : b = 0
  · have ht1 := transitionSmall_zero V (hb0 ▸ ht)
    simp [ht1, hb0]
  have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  by_cases hbe : b ≤ e / 2
  · let n : ℕ := ⌊e / b⌋₊
    have hn_le : (n : ℝ) * b ≤ e := (le_div_iff₀ hbpos).mp
      (Nat.floor_le (by positivity))
    have hn_gt : e - b < (n : ℝ) * b := by
      have hh := (div_lt_iff₀ hbpos).mp (Nat.lt_floor_add_one (e / b))
      dsimp [n]
      linarith
    have hn_pos : 0 < n := by
      by_contra hn
      have hn0 : n = 0 := by omega
      simp only [hn0, Nat.cast_zero, zero_mul] at hn_gt
      linarith
    have hp (k : ℕ) (hk : k ≤ n) :
        classOf V (t ^ k) ∈ Q.chart.source ∧ dist 1 (classOf V (t ^ k)) < 1 := by
      apply hsmall
      intro j l x
      exact (transitionSmall_pow V ht k j l x).trans
        ((mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hb).trans hn_le)
    have hchart (k : ℕ) (hk : k ≤ n) :
        Q.chart (classOf V (t ^ k)) = k • Q.chart (classOf V t) := by
      induction k with
      | zero => simp [Q.chart_identity]
      | succ k ih =>
        have hk' : k ≤ n := Nat.le_trans (Nat.le_succ k) hk
        rw [pow_succ, map_mul, Q.local_add _ _ (hp k hk').1
          (by simpa using (hp 1 hn_pos).1)
          (by simpa only [pow_succ, map_mul] using (hp (k + 1) hk).1), ih hk']
        simp [add_nsmul]
    have hd : (n : ℝ) * dist 1 (classOf V t) < 1 := by
      have hh := (hp n le_rfl).2
      rw [Q.local_distance _ _ Q.identity_mem (hp n le_rfl).1, Q.chart_identity,
        zero_sub, norm_neg, hchart n le_rfl,
        ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast] at hh
      rw [Q.local_distance _ _ Q.identity_mem (by simpa using (hp 1 hn_pos).1),
        Q.chart_identity, zero_sub, norm_neg]
      exact hh
    have hmul1 := mul_le_mul_of_nonneg_right (le_of_lt hn_gt) (dist_nonneg (x := (1 : Class V)) (y := classOf V t))
    have hmul2 := mul_le_mul_of_nonneg_right hd.le hb
    have hmul3 : (e / 2) * dist 1 (classOf V t) ≤ b := by nlinarith
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ he).mpr
    nlinarith [mul_nonneg hR.le hb]
  · have hlarge : e / 2 < b := lt_of_not_ge hbe
    calc
      dist 1 (classOf V t) ≤ R := hbound _
      _ ≤ 2 * (R + 1) / e * b := by
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ he).mpr
        nlinarith

end
end Ueda.Flat
