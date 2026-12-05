module

public import UedaTypeLinearization.CoverConstruction.FramedTaylorResidual

/-! The canonically normalized tensors of the SAME ambient polynomial
family, transported in the prescribed frame. The actual coefficients,
finite residual and Cauchy bound are assembled into the inherited record. -/

@[expose] public section
open Set Metric Filter
open scoped Topology Manifold ContDiff BigOperators
namespace Ueda.RankOne
noncomputable section
set_option backward.isDefEq.respectTransparency false

def phase (U : Matrix.unitaryGroup (Fin 1) ℂ) (q : ℕ) : ℂ :=
  U.val 0 0 * (U⁻¹).val 0 0 ^ q

theorem phase_norm (U : Matrix.unitaryGroup (Fin 1) ℂ) (q : ℕ) : ‖phase U q‖ = 1 := by
  simp [phase, norm_mul, norm_pow, Main.unitary_scalar_norm_one]

theorem transportedRingTensor_eq {R : Type} [CommRing R] (c : ℂ →+* R)
    (U : Matrix.unitaryGroup (Fin 1) ℂ) (q : ℕ)
    (a : Fin 1 → (Fin q → Fin 1) → R) (o : Fin 1) (v : Fin q → Fin 1) :
    transportedRingTensor q (c.mapMatrix U.val) (c.mapMatrix (U⁻¹).val) a o v =
      c (phase U q) * a 0 (fun _ => 0) := by
  have ho : o = 0 := Subsingleton.elim _ _
  have hv : v = fun _ => 0 := Subsingleton.elim _ _
  subst o; subst v
  simp [transportedRingTensor, phase, mul_assoc, mul_comm, mul_left_comm]

variable {X E J : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {V : J → Set X} {q : ℕ}

def tensorFunction (F : AmbientPolynomialFamily (ι := Fin 1) 𝓘(ℂ, E) V q) (k : J) (x : X) : ℂ :=
  polynomialTensor q (F.polynomial k x) 0 (fun _ => 0)

theorem tensorFunction_holomorphic (F : AmbientPolynomialFamily (ι := Fin 1) 𝓘(ℂ, E) V q) (k : J) :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (tensorFunction F k) (V k) :=
  (F.holomorphic k 0 _).div_const _

theorem tensorFunction_norm (F : AmbientPolynomialFamily (ι := Fin 1) 𝓘(ℂ, E) V q) (k : J) (x : X) :
    ‖tensorFunction F k x‖ = fischerNorm q (F.polynomial k x) := by
  letI : Unique (Fin 1 × (Fin q → Fin 1)) :=
    { default := (0, fun _ => 0), uniq := fun _ => Subsingleton.elim _ _ }
  rw [← norm_polynomialTensorL2, EuclideanSpace.norm_eq]
  simp [tensorFunction, polynomialTensorL2,
    show (default : Fin 1 × (Fin q → Fin 1)) = (0, fun _ => 0) from Subsingleton.elim _ _]

theorem sectionTensor_representative (F : AmbientPolynomialFamily (ι := Fin 1) 𝓘(ℂ, E) V q)
    (hV : ∀ k, IsOpen (V k)) (k : J) (o : Fin 1) (v : Fin q → Fin 1) :
    F.sectionTensor hV k o v = HolomorphicAlong.ofFun 𝓘(ℂ, E) (tensorFunction F k)
      (contMDiffOn_near_subset _ (hV k) subset_rfl _ (tensorFunction_holomorphic F k)) := by
  apply holomorphic_open_section_ext 𝓘(ℂ, E) (V k) (hV k)
  intro x hx
  rw [F.sectionTensor_value]
  have ho : o = 0 := Subsingleton.elim _ _
  have hv : v = fun _ => 0 := Subsingleton.elim _ _
  subst o; subst v
  rfl

def transportedFunction (F : AmbientPolynomialFamily (ι := Fin 1) 𝓘(ℂ, E) V q)
    (k : J) (U : Matrix.unitaryGroup (Fin 1) ℂ) (x : X) : ℂ := phase U q * tensorFunction F k x

theorem transportedFunction_holomorphic (F : AmbientPolynomialFamily (ι := Fin 1) 𝓘(ℂ, E) V q)
    (k : J) (U : Matrix.unitaryGroup (Fin 1) ℂ) :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (transportedFunction F k U) (V k) :=
  contMDiffOn_const.mul (tensorFunction_holomorphic F k)

theorem transportedFunction_bound (F : AmbientPolynomialFamily (ι := Fin 1) 𝓘(ℂ, E) V q)
    (k : J) (U : Matrix.unitaryGroup (Fin 1) ℂ) {B : ℝ} (hB : F.Bounded B) :
    ∀ x ∈ V k, ‖transportedFunction F k U x‖ ≤ B := by
  intro x hx
  simpa only [transportedFunction, norm_mul, phase_norm, one_mul, tensorFunction_norm] using hB k x hx

end
end Ueda.RankOne

namespace Ueda.Geometry.FramedMixedCover
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X Λ J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {C : Set X} {p : J → X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a))}
  {A : Conormal.FramedAuxiliaryCover C p V hV frames K} (G : FramedMixedCover A)

def actualTensorGerm {q : ℕ} (F : AmbientPolynomialFamily (ι := Fin 1) 𝓘(ℂ, ℂ × ℂ) G.domain q)
    (j : ↥G.regularSet) (k : G.Index) (x : X)
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k)
    (U : Matrix.unitaryGroup (Fin 1) ℂ) : Transverse.LocalRing :=
  G.sliceSection j x hx.1 _ (G.testing_point_domains j k hx).2
    (HolomorphicAlong.ofFun _ (RankOne.transportedFunction F k U)
      (contMDiffOn_near_subset _ (G.isOpen k) subset_rfl _
        (RankOne.transportedFunction_holomorphic F k U)))

theorem actualTensorGerm_eq {q : ℕ}
    (F : AmbientPolynomialFamily (ι := Fin 1) 𝓘(ℂ, ℂ × ℂ) G.domain q)
    (j : ↥G.regularSet) (k : G.Index) (x : X)
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k)
    (U : Matrix.unitaryGroup (Fin 1) ℂ) (o : Fin 1) (v : Fin q → Fin 1) :
    transportedRingTensor q (Transverse.scalar.mapMatrix U.val) (Transverse.scalar.mapMatrix (U⁻¹).val)
      (fun i w => G.sliceSection j x hx.1 _ (G.testing_point_domains j k hx).2
        (F.sectionTensor G.isOpen k i w)) o v = G.actualTensorGerm F j k x hx U := by
  rw [RankOne.transportedRingTensor_eq, RankOne.sectionTensor_representative]
  apply Subtype.ext
  rfl

theorem actualTensorGerm_coefficient {q : ℕ}
    (F : AmbientPolynomialFamily (ι := Fin 1) 𝓘(ℂ, ℂ × ℂ) G.domain q)
    (j : ↥G.regularSet) (k : G.Index) (x : X)
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k)
    (U : Matrix.unitaryGroup (Fin 1) ℂ) (n : ℕ) :
    Transverse.germCoefficient (G.actualTensorGerm F j k x hx U) n =
      G.transverseCoefficient j x (RankOne.transportedFunction F k U) n := rfl

def actualCoefficientPolynomial {q : ℕ}
    (F : AmbientPolynomialFamily (ι := Fin 1) 𝓘(ℂ, ℂ × ℂ) G.domain q)
    (j : ↥G.regularSet) (k : G.Index) (x : X) (U : Matrix.unitaryGroup (Fin 1) ℂ) (m : ℕ) :
    (Fin 1 × (Fin q → Fin 1)) → MvPolynomial (Fin 1) ℂ :=
  Transverse.homogeneousPolynomial (m + 1)
    (G.transverseCoefficient j x (RankOne.transportedFunction F k U) (m + 1))

def actualCoefficientData (T : Λ → Λ → X → ℂ) (N : ℕ) {q : ℕ}
    (F : AmbientPolynomialFamily (ι := Fin 1) 𝓘(ℂ, ℂ × ℂ) G.domain q)
    (j : ↥G.regularSet) (k : G.Index) (x : X)
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k)
    (U : Matrix.unitaryGroup (Fin 1) ℂ)
    (hU : U.val 0 0 = T (G.source (Sum.inr j)) (G.source k) x)
    (B : ℝ) (hB : F.Bounded B) :
    ActualCoefficientTaylorData F G.isOpen k (G.originalTaylorModel N j k x hx) U
      (G.actualSliceRestriction T N j k x hx U hU).right B G.eta where
  b := fun _ _ => Transverse.value (G.actualTensorGerm F j k x hx U)
  G := G.actualCoefficientPolynomial F j k x U
  homogeneous m _ := Transverse.homogeneousPolynomial_degree _ _
  residual o v := by
    change transportedRingTensor q (Transverse.scalar.mapMatrix U.val)
      (Transverse.scalar.mapMatrix (U⁻¹).val)
      (fun i w => G.sliceSection j x hx.1 _ (G.testing_point_domains j k hx).2
        (F.sectionTensor G.isOpen k i w)) o v -
      Transverse.scalar (Transverse.value (G.actualTensorGerm F j k x hx U)) -
      (∑ m ∈ Finset.range (N - q + 1), MvPolynomial.eval₂Hom Transverse.scalar
        (fun _ : Fin 1 => Transverse.coordinate) (G.actualCoefficientPolynomial F j k x U m (o, v))) ∈
          Transverse.ideal ^ (N - q + 1)
    rw [G.actualTensorGerm_eq]
    simpa only [originalTaylorModel, actualCoefficientPolynomial, Transverse.eval_homogeneousPolynomial,
      actualTensorGerm_coefficient] using
      Transverse.finite_remainder_after_constant (G.actualTensorGerm F j k x hx U) (N - q + 1)
  cauchy m _ d _ := by
    apply (Transverse.homogeneousPolynomial_coefficient_bound _ _ d).trans
    exact G.transverse_coefficient_bound j k hx (RankOne.transportedFunction_holomorphic F k U)
      (RankOne.transportedFunction_bound F k U hB) (m + 1)

end
end Ueda.Geometry.FramedMixedCover
