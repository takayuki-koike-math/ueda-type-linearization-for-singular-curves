module

public import UedaTypeLinearization.LocalExtension.LagrangeBounds
public import UedaTypeLinearization.LocalExtension.UniformRootSeparation
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The estimate part of Proposition 4.4

UNCOMPILED / opt-in Round5 module.

The output constant is chosen BEFORE the remainder family and its bound M.
Thus the proof is genuinely uniform in the function, and uses a separation
constant derived from compactness, rather than assuming the desired bound.

Scope boundary: a polynomial remainder, holomorphic in the base variable
through the singular fibre, still has to be constructed from the structure
sheaf function. That existence statement (Lemma 4.3) is NOT proved here.
The fixed-parameter construction in NewtonRemainder does not by itself prove it.
-/

@[expose] public section

open Set Metric Polynomial
open scoped BigOperators

namespace Ueda.Extension

noncomputable section

/-- Transfer a fixed outer-annulus estimate into the entire open disc.
No assertion of holomorphic extension across 0 is hidden in this step: it is
precisely the stated differentiability hypothesis on the whole disc. -/
theorem norm_le_on_disc_of_annulus_bound {f : ℂ → ℂ} {c a C : ℝ}
    (hc : 0 < c) (hca : c < a) (hf : DifferentiableOn ℂ f (ball 0 a))
    (houter : ∀ x, c ≤ ‖x‖ → ‖x‖ < a → ‖f x‖ ≤ C) :
    ∀ x, ‖x‖ < a → ‖f x‖ ≤ C := by
  intro x hxa
  by_cases hxc : c ≤ ‖x‖
  · exact houter x hxc hxa
  · have hxc' : ‖x‖ < c := lt_of_not_ge hxc
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hf.diffContOnCl_ball (closedBall_subset_ball hca))
    · intro z hz
      have hzc : ‖z‖ = c := by
        simpa only [mem_sphere, dist_zero_right] using
          (frontier_ball_subset_sphere hz)
      exact houter z hzc.ge (hzc.trans_lt hca)
    · exact subset_closure (mem_ball_zero_iff.mpr hxc')

/-- A closed annulus as an actual compact subset of the complex plane. -/
def closedAnnulus (c a : ℝ) : Set ℂ := {x | c ≤ ‖x‖ ∧ ‖x‖ ≤ a}

theorem isCompact_closedAnnulus (c a : ℝ) : IsCompact (closedAnnulus c a) := by
  apply (isCompact_closedBall (0 : ℂ) a).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · intro x hx
    exact mem_closedBall_zero_iff.mpr hx.2

/-- Derivative nonvanishing at a root follows from the actual Bezout
identity defining polynomial separability; no new analytic input is used. -/
theorem derivative_eval_ne_zero_of_separable {p : ℂ[X]} (hp : p.Separable)
    {z : ℂ} (hz : p.eval z = 0) : p.derivative.eval z ≠ 0 := by
  obtain ⟨u, v, huv⟩ := hp
  intro hd
  have h := congrArg (fun q : ℂ[X] => q.eval z) huv
  have h01 : (0 : ℂ) = 1 := by
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, hz, hd,
      mul_zero, add_zero, Polynomial.eval_one] using h
  exact zero_ne_one h01

/-- Estimate from values on ALL roots of a separable complex polynomial.
The root set is obtained from mathlib's actual multiset of roots; an ordering
of the roots is neither given nor chosen. -/
theorem norm_polynomial_eval_le_on_roots
    (p R : ℂ[X]) (hp : p.Separable) (hR : R.degree < (p.natDegree : WithBot ℕ))
    (b b₀ δ M : ℝ) (hb₀ : 0 ≤ b₀) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hroot : ∀ z, p.eval z = 0 → ‖z‖ ≤ b₀)
    (hsep : ∀ y z, p.eval y = 0 → p.eval z = 0 → y ≠ z → δ ≤ ‖y - z‖)
    (hval : ∀ z, p.eval z = 0 → ‖R.eval z‖ ≤ M)
    (y : ℂ) (hy : ‖y‖ ≤ b) :
    ‖R.eval y‖ ≤ (p.natDegree : ℝ) * ((b + b₀) / δ) ^ (p.natDegree - 1) * M := by
  classical
  let s : Finset ℂ := p.roots.toFinset
  have hcard : s.card = p.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hp)]
    exact IsAlgClosed.card_roots_eq_natDegree
  have hsroot : ∀ z ∈ s, p.eval z = 0 := by
    intro z hz
    exact Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hz)
  have h := norm_polynomial_eval_le_of_separated_values s id R
    (by simpa only [hcard] using hR) b b₀ δ M hb₀ hδ hM
    (fun z hz => hroot z (hsroot z hz))
    (fun z hz w hw hzw => hsep z w (hsroot z hz) (hsroot w hw) hzw)
    (fun z hz => hval z (hsroot z hz)) y hy
  simpa only [hcard] using h

/-- The full uniform estimate step after a holomorphic remainder is available.

The parameter space is the closed annulus, allowing arbitrary monodromy of
its roots. `D` depends only on that family, the degree and the fixed radii;
it does not depend on `R` or `M`. No bounded extension operator is postulated.
The polynomial family is assumed separable on the annulus, the algebraic
form of the simple-root condition. -/
theorem exists_uniform_bound_for_holomorphic_remainders
    (c a b₀ b : ℝ) (hc : 0 < c) (hca : c < a)
    (hb₀ : 0 ≤ b₀) (hbb : b₀ < b) (κ N : ℕ) (hκ : 0 < κ)
    (coeff : ↥(closedAnnulus c a) → ℕ → ℂ)
    (hcoeff : ∀ i, Continuous (fun x => coeff x i))
    (hsep : ∀ x, (coefficientPolynomial coeff N x).Separable)
    (hdegree : ∀ x, (coefficientPolynomial coeff N x).natDegree = κ)
    (hroots : ∀ x z, (coefficientPolynomial coeff N x).eval z = 0 → ‖z‖ ≤ b₀) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (R : ℂ → ℂ[X]) (M : ℝ), 0 ≤ M →
      (∀ x, ‖x‖ < a → (R x).degree < (κ : WithBot ℕ)) →
      (∀ y, ‖y‖ < b → DifferentiableOn ℂ (fun x => (R x).eval y) (ball 0 a)) →
      (∀ x : ↥(closedAnnulus c a), ‖(x : ℂ)‖ < a →
        ∀ z, (coefficientPolynomial coeff N x).eval z = 0 → ‖(R x).eval z‖ ≤ M) →
      ∀ x y, ‖x‖ < a → ‖y‖ < b → ‖(R x).eval y‖ ≤ D * M := by
  letI : CompactSpace ↥(closedAnnulus c a) :=
    isCompact_iff_compactSpace.mp (isCompact_closedAnnulus c a)
  obtain ⟨δ, hδ, hδbound⟩ := exists_uniform_root_separation coeff N hcoeff b₀
    (fun x z _ hz => derivative_eval_ne_zero_of_separable (hsep x) hz)
  let D : ℝ := (κ : ℝ) * ((b + b₀) / δ) ^ (κ - 1)
  have hbpos : 0 < b + b₀ := by linarith
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro R M hM hR hhol hval x y hxa hyb
  apply norm_le_on_disc_of_annulus_bound hc hca (hhol y hyb) _ x hxa
  intro z hcz hza
  let q : ↥(closedAnnulus c a) := ⟨z, hcz, hza.le⟩
  have hbnd := norm_polynomial_eval_le_on_roots
    (coefficientPolynomial coeff N q) (R z) (hsep q)
    (by simpa only [hdegree] using hR z hza)
    b b₀ δ M hb₀ hδ hM (hroots q)
    (fun u v hu hv huv => hδbound q u v (hroots q u hu) (hroots q v hv) hu hv huv)
    (hval q hza) y hyb.le
  simpa only [hdegree, D] using hbnd

end
end Ueda.Extension
