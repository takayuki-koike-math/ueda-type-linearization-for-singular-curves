module

public import UedaTypeLinearization.LocalExtension.LagrangeBounds
public import UedaTypeLinearization.Main.ThinCancellation
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# Uniqueness and linearity after the holomorphic remainder is constructed

UNCOMPILED / opt-in Round5 module.

This is the uniqueness step of Lemma 4.3: on ordinary fibres, distinct roots
uniquely determine the polynomial; continuity of its coefficients extends the
equality through a thin exceptional set. Continuity suffices for this step.
The holomorphic construction/existence of these coefficients is not assumed
as a new conclusion of this module. No normalization function is substituted
for a section of the structure sheaf.
- Core ThinCancellation is an unchanged, Windows-checked FIX15 dependency.
- The output linearity identities are proved from the input interpolation
  identities, not included as assumptions about an extension operator.
-/

@[expose] public section

open Set Polynomial

namespace Ueda.Extension

noncomputable section

/-- No labelling of the roots is necessary for uniqueness on a simple fibre. -/
theorem polynomial_eq_of_eq_on_separable_roots
    (p R S : ℂ[X]) (hp : p.Separable)
    (hR : R.degree < (p.natDegree : WithBot ℕ))
    (hS : S.degree < (p.natDegree : WithBot ℕ))
    (hvalues : ∀ z, p.eval z = 0 → R.eval z = S.eval z) : R = S := by
  classical
  let t : Finset ℂ := p.roots.toFinset
  have htcard : t.card = p.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hp)]
    exact IsAlgClosed.card_roots_eq_natDegree
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq t
    (v := id) Function.injective_id.injOn
  · simpa only [htcard] using hR
  · simpa only [htcard] using hS
  · intro z hz
    exact hvalues z (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hz))

/-- Polynomial-valued uniqueness across the exceptional fibre. The input
contains equality of values on simple roots, not equality of coefficients. -/
theorem remainderFamily_unique {B : Type*} [TopologicalSpace B]
    (U Z : Set B) (hU : IsOpen U) (hZ : interior Z = ∅)
    (p R S : B → ℂ[X]) (κ : ℕ)
    (hp : ∀ x ∈ U, x ∉ Z → (p x).Separable)
    (hκ : ∀ x ∈ U, x ∉ Z → (p x).natDegree = κ)
    (hRdeg : ∀ x ∈ U, (R x).degree < (κ : WithBot ℕ))
    (hSdeg : ∀ x ∈ U, (S x).degree < (κ : WithBot ℕ))
    (hRcoeff : ∀ n, ContinuousOn (fun x => (R x).coeff n) U)
    (hScoeff : ∀ n, ContinuousOn (fun x => (S x).coeff n) U)
    (hvalues : ∀ x ∈ U, x ∉ Z → ∀ z, (p x).eval z = 0 →
      (R x).eval z = (S x).eval z) : EqOn R S U := by
  have hoff : ∀ x ∈ U, x ∉ Z → R x = S x := by
    intro x hx hxZ
    apply polynomial_eq_of_eq_on_separable_roots (p x) (R x) (S x) (hp x hx hxZ)
    · simpa only [hκ x hx hxZ] using hRdeg x hx
    · simpa only [hκ x hx hxZ] using hSdeg x hx
    · exact hvalues x hx hxZ
  intro x hx
  apply Polynomial.ext
  intro n
  exact (Ueda.Main.continuousOn_eq_of_eq_off_empty_interior Z U hZ hU
    (fun x => (R x).coeff n) (fun x => (S x).coeff n) (hRcoeff n) (hScoeff n)
    (fun y hy hyZ => congrArg (fun q : ℂ[X] => q.coeff n) (hoff y hy hyZ))) hx

/-- The sum of two remainders is the remainder of the sum, once the three
remainder families are available and interpolate the corresponding values. -/
theorem remainderFamily_add {B : Type*} [TopologicalSpace B]
    (U Z : Set B) (hU : IsOpen U) (hZ : interior Z = ∅)
    (p R S T : B → ℂ[X]) (κ : ℕ)
    (hp : ∀ x ∈ U, x ∉ Z → (p x).Separable)
    (hκ : ∀ x ∈ U, x ∉ Z → (p x).natDegree = κ)
    (hRdeg : ∀ x ∈ U, (R x).degree < (κ : WithBot ℕ))
    (hSdeg : ∀ x ∈ U, (S x).degree < (κ : WithBot ℕ))
    (hTdeg : ∀ x ∈ U, (T x).degree < (κ : WithBot ℕ))
    (hRcoeff : ∀ n, ContinuousOn (fun x => (R x).coeff n) U)
    (hScoeff : ∀ n, ContinuousOn (fun x => (S x).coeff n) U)
    (hTcoeff : ∀ n, ContinuousOn (fun x => (T x).coeff n) U)
    (hvalues : ∀ x ∈ U, x ∉ Z → ∀ z, (p x).eval z = 0 →
      (T x).eval z = (R x).eval z + (S x).eval z) :
    EqOn T (fun x => R x + S x) U := by
  apply remainderFamily_unique U Z hU hZ p T (fun x => R x + S x) κ hp hκ hTdeg
  · intro x hx
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt (hRdeg x hx) (hSdeg x hx))
  · exact hTcoeff
  · intro n
    simpa only [Polynomial.coeff_add, Pi.add_def] using (hRcoeff n).add (hScoeff n)
  · intro x hx hxZ z hz
    simpa only [Polynomial.eval_add] using hvalues x hx hxZ z hz

/-- Scalar linearity, derived by the same uniqueness argument. -/
theorem remainderFamily_smul {B : Type*} [TopologicalSpace B]
    (U Z : Set B) (hU : IsOpen U) (hZ : interior Z = ∅)
    (p R T : B → ℂ[X]) (κ : ℕ) (c : ℂ)
    (hp : ∀ x ∈ U, x ∉ Z → (p x).Separable)
    (hκ : ∀ x ∈ U, x ∉ Z → (p x).natDegree = κ)
    (hRdeg : ∀ x ∈ U, (R x).degree < (κ : WithBot ℕ))
    (hTdeg : ∀ x ∈ U, (T x).degree < (κ : WithBot ℕ))
    (hRcoeff : ∀ n, ContinuousOn (fun x => (R x).coeff n) U)
    (hTcoeff : ∀ n, ContinuousOn (fun x => (T x).coeff n) U)
    (hvalues : ∀ x ∈ U, x ∉ Z → ∀ z, (p x).eval z = 0 →
      (T x).eval z = c * (R x).eval z) : EqOn T (fun x => c • R x) U := by
  apply remainderFamily_unique U Z hU hZ p T (fun x => c • R x) κ hp hκ hTdeg
  · intro x hx
    exact (Polynomial.degree_smul_le c (R x)).trans_lt (hRdeg x hx)
  · exact hTcoeff
  · intro n
    simpa only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Pi.mul_def] using
      (continuousOn_const.mul (hRcoeff n) : ContinuousOn (fun x => c * (R x).coeff n) U)
  · intro x hx hxZ z hz
    simpa only [Polynomial.eval_smul, smul_eq_mul] using hvalues x hx hxZ z hz

end
end Ueda.Extension
