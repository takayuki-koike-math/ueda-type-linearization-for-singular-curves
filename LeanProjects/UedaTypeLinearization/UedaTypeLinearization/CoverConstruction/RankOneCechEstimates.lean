module

public import UedaTypeLinearization.CoverConstruction.TransversePrincipalSymbol

/-! Exact scalar coordinates for the coefficient sheaf in rank one.
The Cech differential is t * (t^-1)^q * b_k - b_j, and scalar sup bounds
are identical to the inherited Fischer bounds. No primitive estimate is
assumed to follow merely from the sheaf axioms. -/

@[expose] public section
open Set TopologicalSpace
open scoped Topology Manifold ContDiff BigOperators
namespace Ueda.RankOne
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem unitary_inverse_entry (U : Matrix.unitaryGroup (Fin 1) ℂ) :
    (U⁻¹).val 0 0 = (U.val 0 0)⁻¹ := by
  have hn : U.val 0 0 ≠ 0 := by
    intro h
    have hh := Main.unitary_scalar_norm_one U
    simp [h] at hh
  apply mul_left_cancel₀ hn
  have h := congrArg (fun W : Matrix.unitaryGroup (Fin 1) ℂ => W.val 0 0) (mul_inv_cancel U)
  have hh : U.val 0 0 * (U⁻¹).val 0 0 = 1 := by
    change (U.val * (U⁻¹).val) 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 at h
    simpa only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply, ite_true] using h
  exact hh.trans (mul_inv_cancel₀ hn).symm

theorem phase_succ (U : Matrix.unitaryGroup (Fin 1) ℂ) (n : ℕ) :
    phase U (n + 1) = (U.val 0 0)⁻¹ ^ n := by
  have hn : U.val 0 0 ≠ 0 := by
    intro h
    have hh := Main.unitary_scalar_norm_one U
    simp [h] at hh
  rw [phase, unitary_inverse_entry, pow_succ', ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

/-- Degree n+2 in the tower has the scalar flat weight t^(-(n+1)),
matching the small-divisor index used by the inherited criterion. -/
theorem correction_phase (U : Matrix.unitaryGroup (Fin 1) ℂ) (n : ℕ) :
    phase U (n + 2) = (U.val 0 0)⁻¹ ^ (n + 1) := phase_succ U (n + 1)

def scalarCoefficient (q : ℕ) : (Fin 1 → MvPolynomial (Fin 1) ℂ) →+ ℂ where
  toFun P := (P 0).coeff (Finsupp.single 0 q)
  map_zero' := by simp
  map_add' _ _ := by simp

@[simp] theorem scalarCoefficient_monomial (q : ℕ) (a : ℂ) :
    scalarCoefficient q (Transverse.homogeneousPolynomial q a) = a := by
  simp [scalarCoefficient, Transverse.homogeneousPolynomial]

theorem homogeneous_reconstruct (q : ℕ) (P : Fin 1 → MvPolynomial (Fin 1) ℂ)
    (hP : VectorHomogeneous q P) :
    P = Transverse.homogeneousPolynomial q (scalarCoefficient q P) := by
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  apply MvPolynomial.ext
  intro d
  by_cases hd : Finsupp.single (0 : Fin 1) q = d
  · simp [Transverse.homogeneousPolynomial, scalarCoefficient, ← hd]
  · have hz : (P 0).coeff d = 0 := by
      by_contra hn
      have he : d.degree = q := hP 0 d hn
      apply hd
      rw [Transverse.degree_eq_zero_index] at he
      rw [Finsupp.unique_single d]
      simpa using he.symm
    simp [Transverse.homogeneousPolynomial, MvPolynomial.coeff_monomial, hd, hz]

theorem homogeneous_scalar_injective (q : ℕ) (P Q : Fin 1 → MvPolynomial (Fin 1) ℂ)
    (hP : VectorHomogeneous q P) (hQ : VectorHomogeneous q Q) :
    scalarCoefficient q P = scalarCoefficient q Q ↔ P = Q := by
  constructor
  · intro h
    rw [homogeneous_reconstruct q P hP, homogeneous_reconstruct q Q hQ, h]
  · intro h; rw [h]

theorem scalarCoefficient_norm (q : ℕ) (P : Fin 1 → MvPolynomial (Fin 1) ℂ)
    (hP : VectorHomogeneous q P) : ‖scalarCoefficient q P‖ = fischerNorm q P := by
  conv_rhs => rw [homogeneous_reconstruct q P hP]
  exact (Transverse.homogeneousPolynomial_norm q _).symm

theorem transport_monomial (U : Matrix.unitaryGroup (Fin 1) ℂ) (q : ℕ) (a : ℂ) :
    fischerPolynomialTransport U (Transverse.homogeneousPolynomial q a) =
      Transverse.homogeneousPolynomial q (phase U q * a) := by
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp only [fischerPolynomialTransport, matrixOutput, Fin.sum_univ_one,
    matrixSubstitute, Transverse.homogeneousPolynomial,
    ← MvPolynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
    MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', matrixLinearPolynomial]
  simp only [Fin.sum_univ_one, phase, map_mul, map_pow, mul_pow]
  ring

theorem scalarCoefficient_transport (U : Matrix.unitaryGroup (Fin 1) ℂ)
    (q : ℕ) (P : Fin 1 → MvPolynomial (Fin 1) ℂ) (hP : VectorHomogeneous q P) :
    scalarCoefficient q (fischerPolynomialTransport U P) = phase U q * scalarCoefficient q P := by
  conv_lhs => rw [homogeneous_reconstruct q P hP, transport_monomial]
  exact scalarCoefficient_monomial q _

variable {X E J : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] {Z : Set X} {V : J → Set X} {hV : ∀ j, IsOpen (V j)}
  {S : SectionSheaf Z} {T : J → J → X → Matrix.unitaryGroup (Fin 1) ℂ} {q : ℕ}
  (F : PolynomialFrameSheaf 𝓘(ℂ, E) Z V hV S T q)

def zeroCoordinate (b : CechZero S (fun j => centerOpen Z (V j) (hV j))) (j : J) (x : X) : ℂ :=
  scalarCoefficient q (F.toSectionCharts.coordinates j (b j) x)

def oneCoordinate (g : CechOne S (fun j => centerOpen Z (V j) (hV j)))
    (j k : J) (x : X) : ℂ := scalarCoefficient q (F.toOverlapCoordinates.value g j k x)

theorem cocycle_scalar
    (g : CechOne S (fun j => centerOpen Z (V j) (hV j)))
    (hg : IsCechCocycle S (fun j => centerOpen Z (V j) (hV j)) g)
    (j k l : J) (x : X) (hxj : x ∈ Z ∩ V j) (hxk : x ∈ Z ∩ V k) (hxl : x ∈ Z ∩ V l) :
    oneCoordinate F g j k x + phase (T j k x) q * oneCoordinate F g k l x =
      oneCoordinate F g j l x := by
  have h := congrArg (scalarCoefficient q) (F.overlap_cocycle_add g hg j k l x hxj hxk hxl)
  simp only [PolynomialOverlapCoordinates.value] at h
  rw [map_add, scalarCoefficient_transport _ _ _
    (F.toOverlapCoordinates.homogeneous k l (g k l) x)] at h
  exact h

theorem zero_bound_iff (b : CechZero S (fun j => centerOpen Z (V j) (hV j))) (B : ℝ) :
    F.toSectionCharts.Bounded b B ↔ ∀ j x, x ∈ Z ∩ V j → ‖zeroCoordinate F b j x‖ ≤ B := by
  constructor <;> intro h j x hx
  · exact (scalarCoefficient_norm q _ (F.toSectionCharts.homogeneous j (b j) x hx)).le.trans (h j x hx)
  · rw [← scalarCoefficient_norm q _ (F.toSectionCharts.homogeneous j (b j) x hx)]
    exact h j x hx

theorem one_bound_iff (g : CechOne S (fun j => centerOpen Z (V j) (hV j))) (B : ℝ) :
    F.toOverlapCoordinates.Bounded (fun j => Z ∩ V j) g B ↔
      ∀ j k x, x ∈ Z ∩ V j → x ∈ Z ∩ V k → ‖oneCoordinate F g j k x‖ ≤ B := by
  constructor <;> intro h j k x hxj hxk
  · exact (scalarCoefficient_norm q _ (F.toOverlapCoordinates.homogeneous j k (g j k) x)).le.trans
      (h j k x hxj hxk)
  · change fischerNorm q (F.toOverlapCoordinates.coordinates j k (g j k) x) ≤ B
    rw [← scalarCoefficient_norm q _ (F.toOverlapCoordinates.homogeneous j k (g j k) x)]
    exact h j k x hxj hxk

/-- Coordinate formula for the restriction of a zero cochain to an overlap. -/
theorem restricted_zero_coordinates
    (b : CechZero S (fun j => centerOpen Z (V j) (hV j))) (j k : J) (x : X)
    (hxj : x ∈ Z ∩ V j) (hxk : x ∈ Z ∩ V k) :
    F.coordinates j _ inf_le_left
      (S.restrict inf_le_right (b k) - S.restrict inf_le_left (b j)) x =
        fischerPolynomialTransport (T j k x) (F.toSectionCharts.coordinates k (b k) x) -
          F.toSectionCharts.coordinates j (b j) x := by
  let W := fun a => centerOpen Z (V a) (hV a)
  have hx : x ∈ ambientCenterRegion Z (W j ⊓ W k) := by
    rw [ambientCenterRegion_inf, ambientCenterRegion_centerOpen, ambientCenterRegion_centerOpen]
    exact ⟨hxj, hxk⟩
  rw [map_sub, Pi.sub_apply]
  rw [F.frame j k (W j ⊓ W k) inf_le_left inf_le_right _ x hx]
  rw [F.restrict k (W k) (W j ⊓ W k) le_rfl inf_le_right (b k) hx,
    F.restrict j (W j) (W j ⊓ W k) le_rfl inf_le_left (b j) hx]
  rfl

/-- The exact sign and unitary weight of the scalar Cech equation. -/
theorem primitive_scalar_iff
    (g : CechOne S (fun j => centerOpen Z (V j) (hV j)))
    (b : CechZero S (fun j => centerOpen Z (V j) (hV j))) :
    IsCechPrimitive S (fun j => centerOpen Z (V j) (hV j)) g b ↔
      ∀ j k x, x ∈ Z ∩ V j → x ∈ Z ∩ V k →
        phase (T j k x) q * zeroCoordinate F b k x - zeroCoordinate F b j x =
          oneCoordinate F g j k x := by
  have heq (j k : J) (x : X) (hxj : x ∈ Z ∩ V j) (hxk : x ∈ Z ∩ V k) :
      scalarCoefficient q (F.coordinates j _ inf_le_left
        (S.restrict inf_le_right (b k) - S.restrict inf_le_left (b j)) x) =
        phase (T j k x) q * zeroCoordinate F b k x - zeroCoordinate F b j x := by
    rw [restricted_zero_coordinates F b j k x hxj hxk, map_sub,
      scalarCoefficient_transport _ _ _ (F.toSectionCharts.homogeneous k (b k) x hxk)]
    rfl
  constructor
  · intro h j k x hxj hxk
    have hp := h j k _ inf_le_left inf_le_right
    rw [S.restrict_id] at hp
    rw [← heq j k x hxj hxk, hp]
    rfl
  · intro h j k A hj hk
    have hp : S.restrict inf_le_right (b k) - S.restrict inf_le_left (b j) = g j k := by
      apply F.injective j _ inf_le_left
      intro x hx
      have hh : x ∈ Z ∩ V j ∧ x ∈ Z ∩ V k := by
        simpa only [ambientCenterRegion_inf, ambientCenterRegion_centerOpen, mem_inter_iff] using hx
      apply (homogeneous_scalar_injective q _ _
        (F.homogeneous j _ inf_le_left _ x hx) (F.homogeneous j _ inf_le_left _ x hx)).mp
      exact (heq j k x hh.1 hh.2).trans (h j k x hh.1 hh.2)
    have hr := congrArg (S.restrict (le_inf hj hk)) hp
    simpa only [map_sub, S.restrict_comp] using hr

/-- A scalar estimate for the actual flat coefficient sections supplies
the inherited hsolve with EXACTLY the same K, without q-dependent loss.
The scalar estimate remains an explicit input, not a newly assumed fact. -/
theorem bounded_primitive_of_scalar_estimate (K : ℝ)
    (estimate : ∀ g B, 0 ≤ B →
      (∀ j k x, x ∈ Z ∩ V j → x ∈ Z ∩ V k → ‖oneCoordinate F g j k x‖ ≤ B) →
      CechCoboundary S (fun j => centerOpen Z (V j) (hV j)) g →
      ∃ b, (∀ j k x, x ∈ Z ∩ V j → x ∈ Z ∩ V k →
        phase (T j k x) q * zeroCoordinate F b k x - zeroCoordinate F b j x =
          oneCoordinate F g j k x) ∧
        ∀ j x, x ∈ Z ∩ V j → ‖zeroCoordinate F b j x‖ ≤ K * B) :
    ∀ g B, 0 ≤ B → F.toOverlapCoordinates.Bounded (fun j => Z ∩ V j) g B →
      CechCoboundary S (fun j => centerOpen Z (V j) (hV j)) g →
      ∃ b, IsCechPrimitive S (fun j => centerOpen Z (V j) (hV j)) g b ∧
        F.toSectionCharts.Bounded b (K * B) := by
  intro g B hB hg hc
  obtain ⟨b, hb, hn⟩ := estimate g B hB ((one_bound_iff F g B).mp hg) hc
  exact ⟨b, (primitive_scalar_iff F g b).mpr hb, (zero_bound_iff F b (K * B)).mpr hn⟩

end
end Ueda.RankOne
