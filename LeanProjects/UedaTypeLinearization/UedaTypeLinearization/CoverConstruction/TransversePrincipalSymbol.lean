module

public import UedaTypeLinearization.CoverConstruction.GradedIdealQuotient

/-! The actual graded transverse local ring has its canonical coefficient
coordinate. Its kernel, surjectivity and scalar law are proved from the
analytic factorization in Round22. -/

@[expose] public section
open Set
open scoped BigOperators
namespace Ueda.Transverse
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem coefficient_mul_coordinate_pow (f : LocalRing) (q n : ℕ) :
    germCoefficient (f * coordinate ^ q) (n + q) = germCoefficient f n := by
  simp only [← series_coeff, map_mul, map_pow, series_coordinate,
    PowerSeries.coeff_mul_X_pow]

theorem coefficient_mul_of_order (a f : LocalRing) (q : ℕ) (hf : f ∈ ideal ^ q) :
    germCoefficient (a * f) q = value a * germCoefficient f q := by
  obtain ⟨b, rfl⟩ := exists_factor_of_coefficients_zero f q ((mem_ideal_pow_iff f q).mp hf)
  have h1 : a * (coordinate ^ q * b) = (a * b) * coordinate ^ q := by ring
  rw [h1, mul_comm (coordinate ^ q) b]
  have h2 := coefficient_mul_coordinate_pow (a * b) q 0
  have h3 := coefficient_mul_coordinate_pow b q 0
  simp only [zero_add, germCoefficient_zero, map_mul] at h2 h3
  rw [h2, h3]

def coefficientLinear (q : ℕ) : ↥(ideal ^ q) →ₛₗ[value] ℂ where
  toFun f := germCoefficient f q
  map_add' f g := germCoefficient_add _ _ q
  map_smul' a f := coefficient_mul_of_order a f q f.property

def symbol (q : ℕ) : Graded.Piece ideal q →ₛₗ[value] ℂ :=
  (Graded.next ideal q).liftQ (coefficientLinear q) (by
    intro f hf
    exact coefficients_zero_of_mem_ideal_pow f (q + 1) hf (by omega))

@[simp] theorem symbol_mk (q : ℕ) (f : ↥(ideal ^ q)) :
    symbol q (Graded.mk ideal q f) = germCoefficient f q := rfl

theorem coefficient_zero_iff_next (q : ℕ) (f : ↥(ideal ^ q)) :
    germCoefficient f q = 0 ↔ (f : LocalRing) ∈ ideal ^ (q + 1) := by
  constructor
  · intro h
    apply mem_ideal_pow_of_coefficients_zero
    intro n hn
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl | hlt
    · exact h
    · exact coefficients_zero_of_mem_ideal_pow f q f.property hlt
  · intro h
    exact coefficients_zero_of_mem_ideal_pow f (q + 1) h (by omega)

theorem symbol_injective (q : ℕ) : Function.Injective (symbol q) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨f, rfl⟩ := (Graded.next ideal q).mkQ_surjective z
  exact (Graded.mk_eq_zero ideal q f).mpr ((coefficient_zero_iff_next q f).mp hz)

def monomialClass (q : ℕ) (a : ℂ) : Graded.Piece ideal q :=
  Graded.mk ideal q ⟨scalar a * coordinate ^ q,
    (ideal ^ q).mul_mem_left _ (Ideal.pow_mem_pow coordinate_mem q)⟩

@[simp] theorem symbol_monomialClass (q : ℕ) (a : ℂ) : symbol q (monomialClass q a) = a := by
  change germCoefficient (scalar a * coordinate ^ q) q = a
  simpa only [zero_add, germCoefficient_zero, value_scalar] using
    coefficient_mul_coordinate_pow (scalar a) q 0

theorem symbol_surjective (q : ℕ) : Function.Surjective (symbol q) :=
  fun a => ⟨monomialClass q a, symbol_monomialClass q a⟩

def symbolEquiv (q : ℕ) : Graded.Piece ideal q ≃+ ℂ :=
  AddEquiv.ofBijective (symbol q).toAddMonoidHom ⟨symbol_injective q, symbol_surjective q⟩

def reducedValue : (LocalRing ⧸ ideal) →+* ℂ := Ideal.Quotient.lift ideal value (fun _ h => h)

theorem symbol_reduced_smul (q : ℕ) (a : LocalRing ⧸ ideal) (z : Graded.Piece ideal q) :
    symbol q (a • z) = reducedValue a * symbol q z := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨f, rfl⟩ := (Graded.next ideal q).mkQ_surjective z
  change germCoefficient (a * (f : LocalRing)) q = value a * germCoefficient f q
  exact coefficient_mul_of_order a f q f.property

/-- The inherited normalPrincipalPolynomial is EXACTLY the degree-q
normalized derivative, for every actual germ, without an order premise. -/
theorem normalPrincipal_eq (q : ℕ) (f : Fin 1 → LocalRing) :
    normalPrincipalPolynomial (finiteTaylor q) f =
      fun i => homogeneousPolynomial q (germCoefficient (f i) q) i := by
  funext i
  apply MvPolynomial.ext
  intro d
  have he := polynomialJetRepresentative_spec q ((finiteTaylor q).toRingHom (f i))
  have he' : polynomialJetMk q (normalTaylorPolynomial (finiteTaylor q) f i) =
      polynomialJetMk q (truncatedPolynomial q (series (f i))) := he
  rw [normalPrincipalPolynomial, coeff_tensorPolynomial_polynomialTensor]
  by_cases hd : d.degree = q
  · rw [if_pos hd]
    rw [polynomialJet_coeff_eq q _ _ he' d hd.le, truncatedPolynomial_coeff, if_pos hd.le]
    have hd0 : d 0 = q := (degree_eq_zero_index d).symm.trans hd
    have hds : d = Finsupp.single 0 q := by rw [Finsupp.unique_single d]; simpa using hd0
    simp [homogeneousPolynomial, hds]
  · rw [if_neg hd]
    have hne : Finsupp.single (0 : Fin 1) q ≠ d := by
      intro h
      apply hd
      rw [← h, Finsupp.degree_single]
    simp [homogeneousPolynomial, MvPolynomial.coeff_monomial, hne]

theorem homogeneousPolynomial_norm (q : ℕ) (a : ℂ) :
    fischerNorm q (homogeneousPolynomial (α := Fin 1) q a) = ‖a‖ := by
  letI : Unique (Fin 1 × (Fin q → Fin 1)) :=
    { default := (0, fun _ => 0), uniq := fun _ => Subsingleton.elim _ _ }
  have hw (v : Fin q → Fin 1) : wordExponent v = Finsupp.single 0 q := by
    have hd := wordExponent_degree v
    rw [degree_eq_zero_index] at hd
    rw [Finsupp.unique_single (wordExponent v)]
    simpa using hd
  have hm : (Finsupp.single (0 : Fin 1) q).multinomial = 1 := by
    simpa [Finsupp.multinomial] using Nat.div_self (Nat.factorial_pos q)
  rw [← norm_polynomialTensorL2, EuclideanSpace.norm_eq]
  simp [polynomialTensorL2, polynomialTensor, homogeneousPolynomial, hw, hm]

theorem principal_norm (q : ℕ) (f : Fin 1 → LocalRing) :
    fischerNorm q (normalPrincipalPolynomial (finiteTaylor q) f) =
      ‖germCoefficient (f 0) q‖ := by
  rw [normalPrincipal_eq]
  have he : (fun i : Fin 1 => homogeneousPolynomial q (germCoefficient (f i) q) i) =
      homogeneousPolynomial q (germCoefficient (f 0) q) := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  rw [he]
  exact homogeneousPolynomial_norm q _

end
end Ueda.Transverse
