module
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Tactic

/-! A local ingredient for the Koike--Uehara Section 8 route.
On the quarter unit disc, Borel--Caratheodory gives explicit oscillation
and modulus-deficit bounds. No Ueda estimate or geometric background
premise is used. The global finite-cover argument is developed in separate modules. -/

@[expose] public section
open Set Metric
namespace UedaNext

/-- A holomorphic function with values in the closed unit disc has
oscillation bounded by four times its modulus deficit on the quarter disc.
The closed target disc, including deficit zero, is handled by an epsilon
limit; no strict-boundary shortcut is assumed. -/
theorem unitDisc_oscillation_quarter {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1))
    (hunit : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1)
    {z w : ℂ} (hz : ‖z‖ < (1 : ℝ) / 4) (hw : ‖w‖ < (1 : ℝ) / 4) :
    ‖f z - f w‖ ≤ 4 * (1 - ‖f w‖) := by
  have hz1 : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
  have hw1 : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
  have hwbound := hunit w hw1
  by_cases ha : f w = 0
  · simpa [ha] using (hunit z hz1).trans (by norm_num : (1 : ℝ) ≤ 4)
  have hn : ‖f w‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hnc : (‖f w‖ : ℂ) ≠ 0 := by exact_mod_cast hn
  let c : ℂ := (starRingEnd ℂ) (f w) / (‖f w‖ : ℂ)
  have hc : ‖c‖ = 1 := by
    dsimp [c]
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), div_self hn]
  have hca : c * f w = (‖f w‖ : ℂ) := by
    dsimp [c]
    rw [div_mul_eq_mul_div, mul_comm ((starRingEnd ℂ) (f w)) (f w),
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    field_simp
  have hmap : MapsTo (fun y : ℂ => y + w) (ball 0 ((3 : ℝ) / 4)) (ball 0 1) := by
    intro y hy
    apply mem_ball_zero_iff.mpr
    have hy' := mem_ball_zero_iff.mp hy
    exact (norm_add_le y w).trans_lt (by linarith)
  have hsmall : ‖z - w‖ < (1 : ℝ) / 2 :=
    (norm_sub_le z w).trans_lt (by linarith)
  have hzw : z - w ∈ ball (0 : ℂ) ((3 : ℝ) / 4) :=
    mem_ball_zero_iff.mpr (by linarith)
  let g : ℂ → ℂ := fun y => c * f (y + w) - (‖f w‖ : ℂ)
  have hg : DifferentiableOn ℂ g (ball 0 ((3 : ℝ) / 4)) :=
    ((hf.comp (differentiable_id.add_const w).differentiableOn hmap).const_mul c).sub_const _
  have hg0 : g 0 = 0 := by simp [g, hca]
  have hgnorm : ‖g (z - w)‖ = ‖f z - f w‖ := by
    dsimp [g]
    rw [sub_add_cancel, ← hca, ← mul_sub, norm_mul, hc, one_mul]
  apply le_of_forall_pos_le_add
  intro ε hε
  let M : ℝ := 1 - ‖f w‖ + ε / 4
  have hM : 0 < M := by dsimp [M]; linarith
  have hgre : MapsTo g (ball 0 ((3 : ℝ) / 4)) {q | q.re ≤ M} := by
    intro y hy
    have hr := Complex.re_le_norm (c * f (y + w))
    rw [norm_mul, hc, one_mul] at hr
    have hfbound := hunit (y + w) (hmap hy)
    change (c * f (y + w) - (‖f w‖ : ℂ)).re ≤ M
    simp only [Complex.sub_re, Complex.ofReal_re]
    dsimp [M]
    linarith
  have hb := Complex.borelCaratheodory_zero hM hg hgre (by norm_num) hzw hg0
  rw [hgnorm] at hb
  have hden : 0 < (3 : ℝ) / 4 - ‖z - w‖ := by linarith
  have hratio : 2 * M * ‖z - w‖ / ((3 : ℝ) / 4 - ‖z - w‖) ≤ 4 * M := by
    apply (div_le_iff₀ hden).mpr
    nlinarith [mul_nonneg hM.le (sub_nonneg.mpr hsmall.le)]
  exact (hb.trans hratio).trans_eq (by dsimp [M]; ring)

/-- The corresponding comparison of modulus deficits, with constant five. -/
theorem unitDisc_deficit_quarter {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1))
    (hunit : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1)
    {z w : ℂ} (hz : ‖z‖ < (1 : ℝ) / 4) (hw : ‖w‖ < (1 : ℝ) / 4) :
    1 - ‖f z‖ ≤ 5 * (1 - ‖f w‖) := by
  have h := unitDisc_oscillation_quarter hf hunit hz hw
  have htri := norm_sub_le (f z) (f z - f w)
  have he : f z - (f z - f w) = f w := by ring
  rw [he] at htri
  linarith

/-- The same oscillation bound in an arbitrary coordinate disc. -/
theorem disc_oscillation_quarter {f : ℂ → ℂ} {a z w : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball a r))
    (hunit : ∀ p ∈ ball a r, ‖f p‖ ≤ 1)
    (hz : dist z a < r / 4) (hw : dist w a < r / 4) :
    ‖f z - f w‖ ≤ 4 * (1 - ‖f w‖) := by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  let g : ℂ → ℂ := fun v => f ((r : ℂ) * v + a)
  have hmap : MapsTo (fun v : ℂ => (r : ℂ) * v + a) (ball 0 1) (ball a r) := by
    intro v hv
    change dist ((r : ℂ) * v + a) a < r
    rw [dist_eq_norm, add_sub_cancel_right, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
    have hv' := mem_ball_zero_iff.mp hv
    nlinarith
  have hg : DifferentiableOn ℂ g (ball 0 1) :=
    hf.comp ((differentiable_id.const_mul (r : ℂ)).add_const a).differentiableOn hmap
  have hgu : ∀ v ∈ ball (0 : ℂ) 1, ‖g v‖ ≤ 1 := fun v hv => hunit _ (hmap hv)
  have hs (p : ℂ) (hp : dist p a < r / 4) : ‖(p - a) / (r : ℂ)‖ < (1 : ℝ) / 4 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    apply (div_lt_iff₀ hr).mpr
    rw [dist_eq_norm] at hp
    nlinarith
  have he (p : ℂ) : (r : ℂ) * ((p - a) / (r : ℂ)) + a = p := by
    field_simp
    ring
  have hb := unitDisc_oscillation_quarter hg hgu (hs z hz) (hs w hw)
  simpa only [g, he] using hb

/-- The corresponding deficit bound in an arbitrary coordinate disc. -/
theorem disc_deficit_quarter {f : ℂ → ℂ} {a z w : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball a r))
    (hunit : ∀ p ∈ ball a r, ‖f p‖ ≤ 1)
    (hz : dist z a < r / 4) (hw : dist w a < r / 4) :
    1 - ‖f z‖ ≤ 5 * (1 - ‖f w‖) := by
  have h := disc_oscillation_quarter hr hf hunit hz hw
  have htri := norm_sub_le (f z) (f z - f w)
  have he : f z - (f z - f w) = f w := by ring
  rw [he] at htri
  linarith

noncomputable def phase (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

theorem norm_phase {z : ℂ} (hz : z ≠ 0) : ‖phase z‖ = 1 := by
  simp only [phase, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hz)]

/-- The error made by replacing a nonzero value in the closed unit disc
by its unitary phase is exactly its modulus deficit. -/
theorem norm_phase_sub {z : ℂ} (hz : z ≠ 0) (hb : ‖z‖ ≤ 1) :
    ‖phase z - z‖ = 1 - ‖z‖ := by
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  have hscale : phase z * (‖z‖ : ℂ) = z := div_mul_cancel₀ _ hn
  have he : phase z - z = phase z * ((1 - ‖z‖ : ℝ) : ℂ) := by
    push_cast
    rw [mul_sub, mul_one, hscale]
  rw [he, norm_mul, norm_phase hz, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hb)]

/-- The five-error phase estimate at an overlap point. The local
oscillation/deficit bounds, once obtained for an actual cochain, give a
uniform gauge residual. The transition is a pointwise unitary value and
need not be constant on a possibly disconnected ambient overlap. -/
theorem phase_overlap_bound {a b a' b' t : ℂ} {A D B : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hatop : ‖a‖ ≤ 1) (hbtop : ‖b‖ ≤ 1)
    (ht : ‖t‖ = 1)
    (hada : 1 - ‖a‖ ≤ D * B) (hadb : 1 - ‖b‖ ≤ D * B)
    (hoa : ‖a' - a‖ ≤ A * B) (hob : ‖b - b'‖ ≤ A * B)
    (hδ : ‖t * b' - a'‖ ≤ B) :
    ‖t * phase b - phase a‖ ≤ (1 + 2 * A + 2 * D) * B := by
  have hphasea : ‖a - phase a‖ ≤ D * B := by
    rw [norm_sub_rev, norm_phase_sub ha hatop]
    exact hada
  have hphaseb : ‖t * (phase b - b)‖ ≤ D * B := by
    rw [norm_mul, ht, one_mul, norm_phase_sub hb hbtop]
    exact hadb
  have htb : ‖t * (b - b')‖ ≤ A * B := by
    rwa [norm_mul, ht, one_mul]
  have he : t * phase b - phase a =
      (t * (phase b - b) + t * (b - b')) + (t * b' - a') + (a' - a) + (a - phase a) := by
    ring
  rw [he]
  calc
    _ ≤ (‖t * (phase b - b)‖ + ‖t * (b - b')‖) + ‖t * b' - a'‖ +
        ‖a' - a‖ + ‖a - phase a‖ := by
      have h1 := norm_add_le (t * (phase b - b)) (t * (b - b'))
      have h2 := norm_add_le (t * (phase b - b) + t * (b - b')) (t * b' - a')
      have h3 := norm_add_le
        (t * (phase b - b) + t * (b - b') + (t * b' - a')) (a' - a)
      have h4 := norm_add_le
        (t * (phase b - b) + t * (b - b') + (t * b' - a') + (a' - a)) (a - phase a)
      linarith
    _ ≤ (D * B + A * B) + B + A * B + D * B := by gcongr
    _ = (1 + 2 * A + 2 * D) * B := by ring

/-- Boundary regression: a value of modulus one makes the oscillation
bound exactly zero; the theorem did not assume a strict target bound. -/
theorem quarter_constant_of_unit_value {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1))
    (hunit : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1)
    {z w : ℂ} (hz : ‖z‖ < (1 : ℝ) / 4) (hw : ‖w‖ < (1 : ℝ) / 4)
    (he : ‖f w‖ = 1) : f z = f w := by
  have h := unitDisc_oscillation_quarter hf hunit hz hw
  rw [he] at h
  have hn : ‖f z - f w‖ = 0 := le_antisymm (by simpa using h) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

end UedaNext


