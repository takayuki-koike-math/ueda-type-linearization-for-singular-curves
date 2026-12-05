module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Tactic

/-!
# Uniform separation of simple roots in a compact family

UNCOMPILED / opt-in Round5 module.

This supplies the compactness step used on an annulus in Proposition 4.4.
No global ordering of roots is assumed. Instead, the polynomial divided
 difference extends continuously to the diagonal, where it is the derivative.
The closed set of distinct root pairs is realized using this divided difference;
its distance to the diagonal is positive by simplicity and compactness.

Coefficients are a fixed finite family of continuous functions. Turning the
manuscript's discriminant hypothesis into the simple-root hypothesis, and
identifying this finite representation with the prepared equation, are explicit
remaining application steps, not hidden conclusions of this file.
-/

@[expose] public section

open Set Metric Polynomial

namespace Ueda.Extension

noncomputable section

/-- Polynomial divided difference of the monomial `z^n`, without division. -/
def powerDifference : ℕ → ℂ → ℂ → ℂ
  | 0, _, _ => 0
  | n + 1, y, z => y ^ n + z * powerDifference n y z

theorem sub_mul_powerDifference (n : ℕ) (y z : ℂ) :
    (y - z) * powerDifference n y z = y ^ n - z ^ n := by
  induction n with
  | zero => simp [powerDifference]
  | succ n ih =>
    simp only [powerDifference, pow_succ]
    calc
      (y - z) * (y ^ n + z * powerDifference n y z) =
          y ^ n * y - z * y ^ n + z * ((y - z) * powerDifference n y z) := by ring
      _ = y ^ n * y - z ^ n * z := by rw [ih]; ring

theorem powerDifference_diagonal (n : ℕ) (z : ℂ) :
    powerDifference n z z = (n : ℂ) * z ^ (n - 1) := by
  have hs : ∀ k : ℕ, powerDifference (k + 1) z z = ((k + 1 : ℕ) : ℂ) * z ^ k := by
    intro k
    induction k with
    | zero => simp [powerDifference]
    | succ k ih =>
      change z ^ (k + 1) + z * powerDifference (k + 1) z z = _
      rw [ih, pow_succ]
      push_cast
      ring
  cases n with
  | zero => simp [powerDifference]
  | succ n => simpa only [Nat.add_sub_cancel] using hs n

@[fun_prop] theorem continuous_powerDifference (n : ℕ) :
    Continuous (fun yz : ℂ × ℂ => powerDifference n yz.1 yz.2) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact (continuous_fst.pow n).add (continuous_snd.mul ih)

/-- A polynomial with a fixed finite coefficient list, including possible
leading zeros. This is an actual `Polynomial`, not a postulated family of roots. -/
def coefficientPolynomial {B : Type*} (c : B → ℕ → ℂ) : ℕ → B → ℂ[X]
  | 0, _ => 0
  | n + 1, x => coefficientPolynomial c n x + C (c x n) * X ^ n

/-- Its polynomial divided difference. -/
def coefficientDifference {B : Type*} (c : B → ℕ → ℂ) : ℕ → B → ℂ → ℂ → ℂ
  | 0, _, _, _ => 0
  | n + 1, x, y, z => coefficientDifference c n x y z + c x n * powerDifference n y z

theorem coefficientDifference_identity {B : Type*} (c : B → ℕ → ℂ)
    (n : ℕ) (x : B) (y z : ℂ) :
    (y - z) * coefficientDifference c n x y z =
      (coefficientPolynomial c n x).eval y - (coefficientPolynomial c n x).eval z := by
  induction n with
  | zero => simp [coefficientDifference, coefficientPolynomial]
  | succ n ih =>
    simp only [coefficientDifference, coefficientPolynomial, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    calc
      (y - z) * (coefficientDifference c n x y z + c x n * powerDifference n y z) =
          (y - z) * coefficientDifference c n x y z +
            c x n * ((y - z) * powerDifference n y z) := by ring
      _ = _ := by rw [ih, sub_mul_powerDifference]; ring

theorem coefficientDifference_diagonal {B : Type*} (c : B → ℕ → ℂ)
    (n : ℕ) (x : B) (z : ℂ) :
    coefficientDifference c n x z z = (coefficientPolynomial c n x).derivative.eval z := by
  induction n with
  | zero => simp [coefficientDifference, coefficientPolynomial]
  | succ n ih =>
    simp only [coefficientDifference, coefficientPolynomial, Polynomial.derivative_add,
      Polynomial.derivative_C_mul_X_pow, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      powerDifference_diagonal, ih]
    ring

@[fun_prop] theorem continuous_coefficientPolynomial_eval {B : Type*} [TopologicalSpace B]
    (c : B → ℕ → ℂ) (n : ℕ) (hc : ∀ i, Continuous (fun x => c x i)) :
    Continuous (fun t : B × ℂ => (coefficientPolynomial c n t.1).eval t.2) := by
  induction n with
  | zero => simpa only [coefficientPolynomial, Polynomial.eval_zero] using
      (continuous_const : Continuous (fun _ : B × ℂ => (0 : ℂ)))
  | succ n ih =>
    simpa only [coefficientPolynomial, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Pi.add_def, Pi.mul_def, Pi.pow_def, Function.comp_def] using
      ih.add (((hc n).comp continuous_fst).mul (continuous_snd.pow n))

@[fun_prop] theorem continuous_coefficientDifference {B : Type*} [TopologicalSpace B]
    (c : B → ℕ → ℂ) (n : ℕ) (hc : ∀ i, Continuous (fun x => c x i)) :
    Continuous (fun t : B × (ℂ × ℂ) => coefficientDifference c n t.1 t.2.1 t.2.2) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact ih.add (((hc n).comp continuous_fst).mul
      ((continuous_powerDifference n).comp continuous_snd))

/-- The separation constant is derived, not assumed. The result applies to
all distinct roots in the given closed disc simultaneously, including when
individual roots cannot be numbered continuously on the parameter space. -/
theorem exists_uniform_root_separation {B : Type*} [TopologicalSpace B]
    [CompactSpace B] [T2Space B]
    (c : B → ℕ → ℂ) (n : ℕ) (hc : ∀ i, Continuous (fun x => c x i))
    (b₀ : ℝ)
    (hsimple : ∀ x z, ‖z‖ ≤ b₀ → (coefficientPolynomial c n x).eval z = 0 →
      (coefficientPolynomial c n x).derivative.eval z ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y z, ‖y‖ ≤ b₀ → ‖z‖ ≤ b₀ →
      (coefficientPolynomial c n x).eval y = 0 →
      (coefficientPolynomial c n x).eval z = 0 → y ≠ z → δ ≤ ‖y - z‖ := by
  let box : Set (B × (ℂ × ℂ)) :=
    Set.univ ×ˢ (closedBall (0 : ℂ) b₀ ×ˢ closedBall (0 : ℂ) b₀)
  let pairs : Set (B × (ℂ × ℂ)) := box ∩
    {t | (coefficientPolynomial c n t.1).eval t.2.1 = 0 ∧
         (coefficientPolynomial c n t.1).eval t.2.2 = 0 ∧
         coefficientDifference c n t.1 t.2.1 t.2.2 = 0}
  have hbox : IsCompact box := isCompact_univ.prod
    ((isCompact_closedBall (0 : ℂ) b₀).prod (isCompact_closedBall (0 : ℂ) b₀))
  have hy : Continuous (fun t : B × (ℂ × ℂ) =>
      (coefficientPolynomial c n t.1).eval t.2.1) :=
    (continuous_coefficientPolynomial_eval c n hc).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hz : Continuous (fun t : B × (ℂ × ℂ) =>
      (coefficientPolynomial c n t.1).eval t.2.2) :=
    (continuous_coefficientPolynomial_eval c n hc).comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have heq : IsClosed {t : B × (ℂ × ℂ) |
      (coefficientPolynomial c n t.1).eval t.2.1 = 0 ∧
      (coefficientPolynomial c n t.1).eval t.2.2 = 0 ∧
      coefficientDifference c n t.1 t.2.1 t.2.2 = 0} :=
    (isClosed_eq hy continuous_const).inter
      ((isClosed_eq hz continuous_const).inter
        (isClosed_eq (continuous_coefficientDifference c n hc) continuous_const))
  have hpairs : IsCompact pairs := hbox.of_isClosed_subset
    (hbox.isClosed.inter heq) inter_subset_left
  have hnorm : Continuous (fun t : B × (ℂ × ℂ) => ‖t.2.1 - t.2.2‖) := by
    fun_prop
  have hpos : ∀ t ∈ pairs, (0 : ℝ) < ‖t.2.1 - t.2.2‖ := by
    intro t ht
    apply norm_pos_iff.mpr
    intro hzero
    have hequal : t.2.1 = t.2.2 := sub_eq_zero.mp hzero
    have hroot := ht.2.1
    have hdiff := ht.2.2.2
    have hb : ‖t.2.1‖ ≤ b₀ := by
      simpa only [mem_closedBall_zero_iff] using ht.1.2.1
    have hneq := hsimple t.1 t.2.1 hb hroot
    rw [← hequal, coefficientDifference_diagonal] at hdiff
    exact hneq hdiff
  obtain ⟨δ, hδ, hbound⟩ := hpairs.exists_forall_le' hnorm.continuousOn hpos
  refine ⟨δ, hδ, ?_⟩
  intro x y z hyb hzb hyr hzr hyz
  apply hbound (x, y, z)
  refine ⟨⟨Set.mem_univ _, ?_, ?_⟩, hyr, hzr, ?_⟩
  · simpa only [mem_closedBall_zero_iff] using hyb
  · simpa only [mem_closedBall_zero_iff] using hzb
  · have hid := coefficientDifference_identity c n x y z
    rw [hyr, hzr, sub_self] at hid
    exact (mul_eq_zero.mp hid).resolve_left (sub_ne_zero.mpr hyz)

end
end Ueda.Extension
