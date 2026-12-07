module
public import UedaTypeLinearization.Normalization.LocalProjection

/-! A bounded monic analytic polynomial family is a finite proper map,
and its actual simple-root locus is an unramified covering. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace
open scoped Topology
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Extension

def baseDisc (a : ℝ) : Opens ℂ := ⟨ball 0 a, isOpen_ball⟩
def coefficientFamily (c : ℂ → ℕ → ℂ) (d : ℕ) (a : ℝ) : baseDisc a → ℂ[X] :=
  fun x => coefficientPolynomial c (d + 1) x.val

theorem coefficientFamily_continuous_eval (c : ℂ → ℕ → ℂ) (d : ℕ) (a : ℝ)
    (hc : ∀ i < d + 1, AnalyticOnNhd ℂ (fun x => c x i) (ball 0 a)) :
    Continuous (fun z : baseDisc a × ℂ => (coefficientFamily c d a z.1).eval z.2) := by
  simpa only [coefficientFamily, coefficientPolynomial_comp_parameter] using
    continuous_coefficientPolynomial_eval_finite (fun x : baseDisc a => c x.val) (d + 1)
      (fun i hi => continuousOn_iff_continuous_restrict.mp (hc i hi).continuousOn)

theorem coefficientFamily_ne_zero (c : ℂ → ℕ → ℂ) (d : ℕ) (a : ℝ)
    (htop : ∀ x ∈ ball (0 : ℂ) a, c x d = 1) (x : baseDisc a) :
    coefficientFamily c d a x ≠ 0 := by
  have hprev : (coefficientPolynomial c d x.val).coeff d = 0 :=
    Polynomial.coeff_eq_zero_of_degree_lt (coefficientPolynomial_degree_lt_length c d x.val)
  have h : (coefficientPolynomial c (d + 1) x.val).coeff d = 1 := by
    simp only [coefficientPolynomial, Polynomial.coeff_add, hprev,
      Polynomial.coeff_C_mul_X_pow, ite_true, zero_add, htop x.val x.property]
  intro hz
  change (coefficientFamily c d a x).coeff d = 1 at h
  rw [hz, coeff_zero] at h
  exact zero_ne_one h

theorem coefficientProjection_proper (c : ℂ → ℕ → ℂ) (d : ℕ) (a b : ℝ)
    (hc : ∀ i < d + 1, AnalyticOnNhd ℂ (fun x => c x i) (ball 0 a))
    (htop : ∀ x ∈ ball (0 : ℂ) a, c x d = 1)
    (hbound : ∀ x ∈ ball (0 : ℂ) a, ∀ y,
      (coefficientPolynomial c (d + 1) x).eval y = 0 → ‖y‖ ≤ b) :
    IsProperMap (rootProjection (coefficientFamily c d a)) :=
  rootProjection_proper _ (coefficientFamily_continuous_eval c d a hc)
    (coefficientFamily_ne_zero c d a htop) b (fun x y hy => hbound x.val x.property y hy)

theorem coefficientProjection_surjective (c : ℂ → ℕ → ℂ) (d : ℕ) (hd : 0 < d) (a : ℝ)
    (htop : ∀ x ∈ ball (0 : ℂ) a, c x d = 1) :
    Function.Surjective (rootProjection (coefficientFamily c d a)) := by
  apply rootProjection_surjective
  intro x
  change 0 < (coefficientPolynomial c (d + 1) x.val).natDegree
  rwa [coefficientPolynomial_natDegree_of_top_one c d x.val (htop x.val x.property)]

theorem coefficientProjection_covering (c : ℂ → ℕ → ℂ) (d : ℕ) (a b : ℝ)
    (hc : ∀ i < d + 1, AnalyticOnNhd ℂ (fun x => c x i) (ball 0 a))
    (htop : ∀ x ∈ ball (0 : ℂ) a, c x d = 1)
    (hbound : ∀ x ∈ ball (0 : ℂ) a, ∀ y,
      (coefficientPolynomial c (d + 1) x).eval y = 0 → ‖y‖ ≤ b)
    (S : Set (baseDisc a))
    (hsep : ∀ x ∈ S, (coefficientFamily c d a x).Separable) :
    IsCoveringMapOn (rootProjection (coefficientFamily c d a)) S := by
  apply (coefficientProjection_proper c d a b hc htop hbound).isClosedMap
    |>.isCoveringMapOn_of_isLocalHomeomorphOn
      (fun x _ => finite_root_fibre _ x (coefficientFamily_ne_zero c d a htop x))
  intro z hz
  suffices h : ∃ e : OpenPartialHomeomorph (RootSpace (coefficientFamily c d a)) (baseDisc a),
      z ∈ e.source ∧ (e : _ → _) = rootProjection (coefficientFamily c d a) by
    obtain ⟨e, he, heq⟩ := h
    exact ⟨e, he, heq.symm⟩
  apply rootProjection_localHomeomorphAt (baseDisc a) (coefficientPolynomial c (d + 1)) z
  · exact analyticOnNhd_coefficientPolynomial_plane c d a (‖z.val.2‖ + 1) hc
      (rootPoint z) ⟨z.val.1.property, mem_ball_zero_iff.mpr (lt_add_one _)⟩
  · rw [Polynomial.deriv]
    exact derivative_eval_ne_zero_of_separable (hsep _ hz) z.property

end
end Ueda.Normalization
