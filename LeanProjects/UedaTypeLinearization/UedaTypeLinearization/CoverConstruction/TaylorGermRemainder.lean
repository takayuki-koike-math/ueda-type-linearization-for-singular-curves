module

public import UedaTypeLinearization.CoverConstruction.FiniteTaylorRing

/-! Vanishing of actual Taylor coefficients is equivalent to membership
in the corresponding power of the transverse maximal ideal. The analytic
factor comes from iterated regularized difference quotients. -/

@[expose] public section
open Set Filter
open scoped Topology Manifold ContDiff BigOperators
namespace Ueda.Transverse
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem iterate_dslope_value {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    (Function.swap dslope (0 : ℂ))^[n] f 0 = coefficient f n := by
  have hp := hf.hasFPowerSeriesAt.has_fpower_series_iterate_dslope_fslope n
  rw [← hp.coeff_zero 1, ← FormalMultilinearSeries.coeff,
    FormalMultilinearSeries.coeff_iterate_fslope, zero_add,
    FormalMultilinearSeries.coeff_ofScalars]
  simp only [coefficient, div_eq_mul_inv, mul_comm]

theorem exists_factor_of_coefficients_zero (f : LocalRing) (N : ℕ)
    (hf : ∀ n < N, germCoefficient f n = 0) :
    ∃ a : LocalRing, f = coordinate ^ N * a := by
  obtain ⟨g, hg, hh⟩ := f.property
  have he : f = HolomorphicAlong.ofFun 𝓘(ℂ) g hh := Subtype.ext hg.symm
  have ha := representative_analytic hh
  let a := (Function.swap dslope (0 : ℂ))^[N] g
  have haa : AnalyticAt ℂ a 0 :=
    (ha.hasFPowerSeriesAt.has_fpower_series_iterate_dslope_fslope N).analyticAt
  refine ⟨ofAnalytic a haa, ?_⟩
  have hall (w : ℂ) : w ^ N * a w = g w := by
    simpa only [a, sub_zero, smul_eq_mul] using
      pow_sub_smul_iterate_dslope_of_zero (f := g) (a := (0 : ℂ)) N (fun n hn => by
        rw [iterate_dslope_value ha n]
        simpa only [he, germCoefficient_ofFun] using hf n hn) w
  apply Subtype.ext
  rw [← hg]
  exact Germ.coe_eq.mpr (.of_forall (fun w => (hall w).symm))

theorem mem_ideal_pow_of_coefficients_zero (f : LocalRing) (N : ℕ)
    (hf : ∀ n < N, germCoefficient f n = 0) : f ∈ ideal ^ N := by
  obtain ⟨a, rfl⟩ := exists_factor_of_coefficients_zero f N hf
  exact (ideal ^ N).mul_mem_right a (Ideal.pow_mem_pow coordinate_mem N)

theorem coefficients_zero_of_mem_ideal_pow (f : LocalRing) (N : ℕ)
    (hf : f ∈ ideal ^ N) {n : ℕ} (hn : n < N) : germCoefficient f n = 0 := by
  have h := (finiteTaylor N).lower_coeff_zero f hf (truncatedPolynomial N (series f)) rfl
    (Finsupp.single (0 : Fin 1) n) (by simpa using hn)
  simpa only [truncatedPolynomial_coeff, Finsupp.degree_single,
    ite_eq_left hn.le, Finsupp.single_eq_same, series_coeff] using h

theorem mem_ideal_pow_iff (f : LocalRing) (N : ℕ) :
    f ∈ ideal ^ N ↔ ∀ n < N, germCoefficient f n = 0 :=
  ⟨fun hf _ hn => coefficients_zero_of_mem_ideal_pow f N hf hn,
    mem_ideal_pow_of_coefficients_zero f N⟩

theorem ideal_eq_span_coordinate : ideal = Ideal.span {coordinate} := by
  apply le_antisymm
  · intro f hf
    obtain ⟨a, ha⟩ := exists_factor_of_coefficients_zero f 1 (by
      intro n hn
      have : n = 0 := by omega
      rw [this, germCoefficient_zero]
      exact hf)
    rw [ha, pow_one]
    exact (Ideal.span {coordinate}).mul_mem_right a (Ideal.subset_span (by simp))
  · exact Ideal.span_le.mpr (by simpa using coordinate_mem)

theorem germCoefficient_sum_monomials (c : ℕ → ℂ) (N n : ℕ) :
    germCoefficient (∑ k ∈ Finset.range N, scalar (c k) * coordinate ^ k) n =
      if n < N then c n else 0 := by
  rw [← series_coeff]
  simp only [map_sum, map_mul, map_pow, series_scalar, series_coordinate,
    PowerSeries.coeff_C_mul_X_pow]
  simp [eq_comm]

theorem finite_remainder (f : LocalRing) (N : ℕ) :
    f - (∑ n ∈ Finset.range N, scalar (germCoefficient f n) * coordinate ^ n) ∈ ideal ^ N := by
  apply mem_ideal_pow_of_coefficients_zero
  intro n hn
  rw [← series_coeff, map_sub, map_sub, series_coeff, series_coeff,
    germCoefficient_sum_monomials, ite_eq_left hn, sub_self]

theorem shifted_finite_remainder (f : LocalRing) (s L : ℕ)
    (hlow : ∀ n < s, germCoefficient f n = 0) :
    f - (∑ m ∈ Finset.range L, scalar (germCoefficient f (m + s)) * coordinate ^ (m + s)) ∈
      ideal ^ L := by
  have h := finite_remainder f (s + L)
  rw [Finset.sum_range_add] at h
  have hz : (∑ n ∈ Finset.range s, scalar (germCoefficient f n) * coordinate ^ n) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    rw [hlow n (Finset.mem_range.mp hn), map_zero, zero_mul]
  rw [hz, zero_add] at h
  have h' : f - (∑ m ∈ Finset.range L, scalar (germCoefficient f (m + s)) * coordinate ^ (m + s)) ∈
      ideal ^ (s + L) := by simpa only [Nat.add_comm s] using h
  exact Ideal.pow_le_pow_right (by omega : L ≤ s + L) h'

theorem finite_remainder_after_constant (f : LocalRing) (L : ℕ) :
    f - scalar (value f) -
      (∑ m ∈ Finset.range L, scalar (germCoefficient f (m + 1)) * coordinate ^ (m + 1)) ∈
        ideal ^ L := by
  have h := finite_remainder f (1 + L)
  rw [Finset.sum_range_add] at h
  simp only [Finset.sum_range_one, germCoefficient_zero, pow_zero, mul_one,
    Nat.add_comm 1, ← sub_sub] at h
  exact Ideal.pow_le_pow_right (by omega : L ≤ L + 1) h

theorem eval_homogeneousPolynomial {α : Type} (n : ℕ) (a : ℂ) (o : α) :
    MvPolynomial.eval₂Hom scalar (fun _ : Fin 1 => coordinate) (homogeneousPolynomial n a o) =
      scalar a * coordinate ^ n := by
  simp [homogeneousPolynomial, MvPolynomial.eval₂Hom_monomial]

theorem coefficient_eval_polynomial (P : MvPolynomial (Fin 1) ℂ) (n : ℕ) :
    germCoefficient (MvPolynomial.eval₂Hom scalar (fun _ => coordinate) P) n =
      P.coeff (Finsupp.single 0 n) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [map_add, germCoefficient_add, hp, hq, MvPolynomial.coeff_add]
  | monomial d a =>
    rw [Finsupp.unique_single d]
    simp only [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_single_index, pow_zero,
      mul_one, MvPolynomial.coeff_monomial]
    rw [← series_coeff, map_mul, map_pow, series_scalar, series_coordinate,
      PowerSeries.coeff_C_mul_X_pow]
    simp [eq_comm]

theorem polynomial_residual_of_coefficients (f : LocalRing) (P : MvPolynomial (Fin 1) ℂ)
    (N : ℕ) (h : ∀ n < N, P.coeff (Finsupp.single 0 n) = germCoefficient f n) :
    f - MvPolynomial.eval₂Hom scalar (fun _ => coordinate) P ∈ ideal ^ N := by
  apply mem_ideal_pow_of_coefficients_zero
  intro n hn
  rw [← series_coeff, map_sub, map_sub, series_coeff, series_coeff,
    coefficient_eval_polynomial, h n hn, sub_self]

theorem taylorHom_eq_zero_iff (N : ℕ) (f : LocalRing) :
    taylorHom N f = 0 ↔ f ∈ ideal ^ (N + 1) := by
  constructor
  · intro h
    apply mem_ideal_pow_of_coefficients_zero
    intro n hn
    have he : polynomialJetMk N (truncatedPolynomial N (series f)) =
        polynomialJetMk N (0 : MvPolynomial (Fin 1) ℂ) := by
      change polynomialJetMk N (truncatedPolynomial N (series f)) = 0 at h
      simpa only [map_zero] using h
    have hc := polynomialJet_coeff_eq N _ _ he (Finsupp.single (0 : Fin 1) n) (by simpa using Nat.le_of_lt_succ hn)
    simpa [truncatedPolynomial_coeff, Nat.le_of_lt_succ hn] using hc
  · intro h
    have he := (finiteTaylor N).eq_of_residual f (0 : MvPolynomial (Fin 1) ℂ) (by simpa using h)
    change taylorHom N f = polynomialJetMk N (0 : MvPolynomial (Fin 1) ℂ) at he
    simpa only [map_zero] using he

theorem taylorHom_kernel (N : ℕ) : RingHom.ker (taylorHom N) = ideal ^ (N + 1) := by
  ext f
  exact taylorHom_eq_zero_iff N f

theorem taylorHom_surjective (N : ℕ) : Function.Surjective (taylorHom N) := by
  intro z
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨MvPolynomial.eval₂Hom scalar (fun _ => coordinate) P, (finiteTaylor N).eval P⟩

end
end Ueda.Transverse
