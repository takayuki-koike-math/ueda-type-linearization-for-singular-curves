module
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Complex.Schwarz

/-! The contraction argument and the bounded Taylor-tail estimate used in
analytic Weierstrass division. These are proved lemmas, not background inputs. -/
@[expose] public section
open Set Metric
open scoped Topology NNReal
namespace Ueda.Preparation
noncomputable section

theorem norm_dslope_le_of_bound {f : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (ball 0 R))
    (hb : ∀ z ∈ ball (0 : ℂ) R, ‖f z‖ ≤ M) {z : ℂ} (hz : z ∈ ball 0 R) :
    ‖dslope f 0 z‖ ≤ (2 / R) * M := by
  have h0 := hb 0 (mem_ball_self hR)
  have hm : MapsTo f (ball 0 R) (closedBall (f 0) (2 * M)) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hb w hw])
  have h := Complex.norm_dslope_le_div_of_mapsTo_ball hf.differentiableOn hm hz
  convert h using 1 <;> ring

theorem analyticOnNhd_iterate_dslope {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) (n : ℕ) :
    AnalyticOnNhd ℂ ((Function.swap dslope (0 : ℂ))^[n] f) (ball 0 R) := by
  induction n with
  | zero => exact hf
  | succ n ih => simpa only [Function.iterate_succ_apply', Function.swap] using ih.dslope 0

theorem norm_iterate_dslope_le {f : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (ball 0 R))
    (hb : ∀ z ∈ ball (0 : ℂ) R, ‖f z‖ ≤ M) (n : ℕ) :
    ∀ z ∈ ball (0 : ℂ) R,
      ‖(Function.swap dslope (0 : ℂ))^[n] f z‖ ≤ (2 / R) ^ n * M := by
  induction n with
  | zero => simpa using hb
  | succ n ih =>
    have ha := analyticOnNhd_iterate_dslope hf n
    intro z hz
    have h := norm_dslope_le_of_bound hR ha ih hz
    simpa only [Function.iterate_succ_apply', Function.swap, pow_succ', mul_assoc] using h

section Banach
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem exists_unique_affine_fixedPoint (Q : A →L[ℂ] A) (e a : A)
    (hsmall : ‖Q‖ * ‖e‖ < 1) : ∃! q : A, q = a + Q (e * q) := by
  let T : A → A := fun q => a + Q (e * q)
  let K : ℝ≥0 := ⟨‖Q‖ * ‖e‖, mul_nonneg (norm_nonneg _) (norm_nonneg _)⟩
  have ht : ContractingWith K T := by
    refine ⟨hsmall, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    simp only [T, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, ← mul_sub]
    change ‖Q (e * (x - y))‖ ≤ (‖Q‖ * ‖e‖) * ‖x - y‖
    exact (Q.le_opNorm _).trans (by
      calc
        ‖Q‖ * ‖e * (x - y)‖ ≤ ‖Q‖ * (‖e‖ * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
        _ = (‖Q‖ * ‖e‖) * ‖x - y‖ := (mul_assoc _ _ _).symm)
  refine ⟨ht.fixedPoint T, ht.fixedPoint_isFixedPt.symm, ?_⟩
  intro q hq
  exact ht.fixedPoint_unique hq.symm

theorem exists_division_of_contraction (Q : A →L[ℂ] A) (m e g : A)
    (hm : ∀ q : A, Q (m * q) = q) (hsmall : ‖Q‖ * ‖e‖ < 1) :
    ∃ q r : A, g = (m - e) * q + r ∧ Q r = 0 := by
  obtain ⟨q, hq, _⟩ := exists_unique_affine_fixedPoint Q e (Q g) hsmall
  refine ⟨q, g - (m - e) * q, by noncomm_ring, ?_⟩
  rw [sub_mul, map_sub, map_sub, hm]
  calc
    Q g - (q - Q (e * q)) = Q g + Q (e * q) - q := by abel
    _ = 0 := sub_eq_zero.mpr hq.symm

end Banach
end
end Ueda.Preparation
