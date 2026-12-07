module
public import UedaTypeLinearization.Background.AnalyticGermNoetherian
public import UedaTypeLinearization.Background.AnalyticPolynomialFactorBridge
public import Mathlib.RingTheory.Nilpotent.Lemmas

/-! Squarefree reduction of principal ideals, applied to the actual
coefficient polynomial ring. This is an algebraic ingredient for C06;
neither a hypersurface equation for every curve nor neighborhood-wide
generation of its full vanishing ideal is assumed or asserted here. -/
@[expose] public section
open Set Polynomial
namespace Ueda.Extension
noncomputable section

theorem exists_squarefree_radical_generator {R : Type*} [CommRing R]
    [IsDomain R] [UniqueFactorizationMonoid R] (f : R) (hf : f ≠ 0) :
    ∃ g : R, Squarefree g ∧ g ∣ f ∧
      (Ideal.span {f}).radical = Ideal.span {g} := by
  letI : StrongNormalizationMonoid R := UniqueFactorizationMonoid.normalizationMonoid
  exact ⟨UniqueFactorizationMonoid.radical f,
    UniqueFactorizationMonoid.squarefree_radical,
    UniqueFactorizationMonoid.radical_dvd_self,
    Ideal.radical_span_singleton_eq_span_radical hf⟩

theorem radical_principal_has_squarefree_generator {R : Type*} [CommRing R]
    [IsDomain R] [UniqueFactorizationMonoid R] (I : Ideal R)
    (f : R) (hf : f ≠ 0) (he : I = (Ideal.span {f}).radical) :
    ∃ g : R, Squarefree g ∧ g ∣ f ∧ I = Ideal.span {g} := by
  obtain ⟨g, hg, hd, he'⟩ := exists_squarefree_radical_generator f hf
  exact ⟨g, hg, hd, he.trans he'⟩

theorem coefficient_polynomial_radical_generator (p : AnalyticCoefficientGerm[X]) (hp : p ≠ 0) :
    ∃ q : AnalyticCoefficientGerm[X], Squarefree q ∧ q ∣ p ∧
      (Ideal.span {p}).radical = Ideal.span {q} :=
  exists_squarefree_radical_generator p hp

theorem coefficient_polynomial_radical_generator_analytic
    (p : AnalyticCoefficientGerm[X]) (hp : p ≠ 0) :
    ∃ q : AnalyticCoefficientGerm[X], Squarefree q ∧ q ∣ p ∧
      (Ideal.span {p}).radical = Ideal.span {q} ∧
      ∃ f : ℂ × ℂ → ℂ, AnalyticAt ℂ f 0 ∧
        (f : Filter.Germ (nhds (0 : ℂ × ℂ)) ℂ) = AnalyticCoefficientGerm.planePolynomial q := by
  obtain ⟨q, hq, hd, he⟩ := coefficient_polynomial_radical_generator p hp
  exact ⟨q, hq, hd, he, AnalyticCoefficientGerm.planePolynomial_representative q⟩

end
end Ueda.Extension
