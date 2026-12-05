module

public import UedaTypeLinearization.CoverConstruction.TransverseGermRing

/-! The genuine finite Taylor ring map: normalized derivatives give a
power-series ring homomorphism, then truncation gives the existing
PolynomialJet (Fin 1) N. No Taylor-map existence assumption is used. -/

@[expose] public section
open Set Filter
open scoped Topology Manifold ContDiff BigOperators
namespace Ueda.Transverse
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem coefficient_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    coefficient (f + g) n = coefficient f n + coefficient g n := by
  simp only [coefficient, iteratedDeriv_add hf.contDiffAt hg.contDiffAt, mul_add]

theorem coefficient_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    coefficient (f * g) n = ∑ i ∈ Finset.range (n + 1), coefficient f i * coefficient g (n - i) := by
  rw [coefficient, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hle : i ≤ n := by simpa using Finset.mem_range.mp hi
  have hfac : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hi' : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have hni : ((n - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - i).factorial_ne_zero
  dsimp [coefficient]
  field_simp
  linear_combination iteratedDeriv i f 0 * iteratedDeriv (n - i) g 0 * hfac

theorem germCoefficient_add (f g : LocalRing) (n : ℕ) :
    germCoefficient (f + g) n = germCoefficient f n + germCoefficient g n := by
  obtain ⟨f₀, hf, ha⟩ := f.property
  obtain ⟨g₀, hg, hb⟩ := g.property
  have he : f = HolomorphicAlong.ofFun 𝓘(ℂ) f₀ ha := Subtype.ext hf.symm
  have he' : g = HolomorphicAlong.ofFun 𝓘(ℂ) g₀ hb := Subtype.ext hg.symm
  subst f; subst g
  exact coefficient_add (representative_analytic ha) (representative_analytic hb) n

theorem germCoefficient_mul (f g : LocalRing) (n : ℕ) :
    germCoefficient (f * g) n =
      ∑ i ∈ Finset.range (n + 1), germCoefficient f i * germCoefficient g (n - i) := by
  obtain ⟨f₀, hf, ha⟩ := f.property
  obtain ⟨g₀, hg, hb⟩ := g.property
  have he : f = HolomorphicAlong.ofFun 𝓘(ℂ) f₀ ha := Subtype.ext hf.symm
  have he' : g = HolomorphicAlong.ofFun 𝓘(ℂ) g₀ hb := Subtype.ext hg.symm
  subst f; subst g
  exact coefficient_mul (representative_analytic ha) (representative_analytic hb) n

def series : LocalRing →+* PowerSeries ℂ where
  toFun f := PowerSeries.mk (germCoefficient f)
  map_one' := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    simpa only [map_one] using germCoefficient_scalar 1 n
  map_zero' := by
    ext n
    rw [PowerSeries.coeff_mk, map_zero]
    simpa only [map_zero, ite_self] using germCoefficient_scalar 0 n
  map_add' f g := by ext n; simp [germCoefficient_add]
  map_mul' f g := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    rw [germCoefficient_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => germCoefficient f i * germCoefficient g j) n]

@[simp] theorem series_coeff (f : LocalRing) (n : ℕ) :
    PowerSeries.coeff n (series f) = germCoefficient f n := by simp [series]

@[simp] theorem series_scalar (a : ℂ) : series (scalar a) = PowerSeries.C a := by
  ext n
  simp [PowerSeries.coeff_C]

@[simp] theorem series_coordinate : series coordinate = PowerSeries.X := by
  ext n
  simp [PowerSeries.coeff_X]

def polynomialEquiv : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)

theorem degree_eq_zero_index (d : Fin 1 →₀ ℕ) : d.degree = d 0 := by
  rw [Finsupp.unique_single d, Finsupp.degree_single]
  simp

theorem jet_eq_of_coeff (N : ℕ) (P Q : MvPolynomial (Fin 1) ℂ)
    (h : ∀ d, d.degree ≤ N → P.coeff d = Q.coeff d) :
    polynomialJetMk N P = polynomialJetMk N Q := by
  apply Ideal.Quotient.eq.mpr
  apply (MvPolynomial.mem_pow_idealOfVars_iff' (N + 1) _).mpr
  intro d hd
  rw [MvPolynomial.coeff_sub, h d (by omega), sub_self]

def truncatedPolynomial (N : ℕ) (a : PowerSeries ℂ) : MvPolynomial (Fin 1) ℂ :=
  polynomialEquiv.symm (PowerSeries.trunc (N + 1) a)

theorem truncatedPolynomial_coeff (N : ℕ) (a : PowerSeries ℂ) (d : Fin 1 →₀ ℕ) :
    (truncatedPolynomial N a).coeff d = if d.degree ≤ N then PowerSeries.coeff (d 0) a else 0 := by
  rw [truncatedPolynomial, polynomialEquiv, MvPolynomial.coeff_uniqueAlgEquiv_symm,
    PowerSeries.coeff_trunc, degree_eq_zero_index]
  simp [Nat.lt_succ_iff]

def seriesJet (N : ℕ) : PowerSeries ℂ →+* PolynomialJet (Fin 1) N where
  toFun a := polynomialJetMk N (truncatedPolynomial N a)
  map_one' := by simp [truncatedPolynomial]
  map_zero' := by simp [truncatedPolynomial]
  map_add' f g := by simp [truncatedPolynomial]
  map_mul' f g := by
    rw [← map_mul]
    apply jet_eq_of_coeff
    intro d hd
    have hd' : d 0 < N + 1 := by rw [← degree_eq_zero_index]; omega
    rw [truncatedPolynomial_coeff, if_pos hd]
    change _ = (polynomialEquiv.symm (PowerSeries.trunc (N + 1) f) *
      polynomialEquiv.symm (PowerSeries.trunc (N + 1) g)).coeff d
    rw [← map_mul]
    rw [polynomialEquiv, MvPolynomial.coeff_uniqueAlgEquiv_symm]
    simpa only [← Polynomial.coe_mul, Polynomial.coeff_coe,
      show (default : Fin 1) = 0 from Subsingleton.elim _ _] using
      PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc f g hd'

@[simp] theorem seriesJet_scalar (N : ℕ) (a : ℂ) :
    seriesJet N (PowerSeries.C a) = polynomialJetMk N (MvPolynomial.C a) := by
  simp [seriesJet, truncatedPolynomial, polynomialEquiv]

theorem seriesJet_coordinate (N : ℕ) :
    seriesJet N PowerSeries.X = polynomialJetMk N (MvPolynomial.X (0 : Fin 1)) := by
  apply jet_eq_of_coeff
  intro d hd
  rw [truncatedPolynomial_coeff, if_pos hd]
  conv_rhs => rw [Finsupp.unique_single d]
  rw [← MvPolynomial.coeff_uniqueAlgEquiv ℂ]
  simp [PowerSeries.coeff_X, Polynomial.coeff_X, eq_comm]

def taylorHom (N : ℕ) : LocalRing →+* PolynomialJet (Fin 1) N := (seriesJet N).comp series

theorem taylorHom_scalar (N : ℕ) :
    (taylorHom N).comp scalar = (polynomialJetMk (ι := Fin 1) N).comp MvPolynomial.C := by
  ext a
  simp [taylorHom]

theorem taylorHom_coordinate (N : ℕ) :
    taylorHom N coordinate = polynomialJetMk N (MvPolynomial.X (0 : Fin 1)) := by
  simp [taylorHom, seriesJet_coordinate]

theorem taylorHom_mem (N : ℕ) (f : LocalRing) (hf : f ∈ ideal) :
    taylorHom N f ∈ polynomialJetIdeal N := by
  apply Ideal.mem_map_of_mem
  rw [← pow_one (MvPolynomial.idealOfVars (Fin 1) ℂ)]
  apply (MvPolynomial.mem_pow_idealOfVars_iff' 1 _).mpr
  intro d hd
  have hz : d.degree = 0 := by omega
  have hzero : d 0 = 0 := by rw [← degree_eq_zero_index, hz]
  rw [truncatedPolynomial_coeff, if_pos (by omega), hzero, series_coeff, germCoefficient_zero]
  exact hf

def finiteTaylor (N : ℕ) : FiniteNormalTaylor scalar ideal (fun _ : Fin 1 => coordinate) N where
  toRingHom := taylorHom N
  scalar := taylorHom_scalar N
  coordinate i := by
    have hi : i = 0 := Subsingleton.elim _ _
    simpa only [hi] using taylorHom_coordinate N
  ideal_mem := taylorHom_mem N

end
end Ueda.Transverse
