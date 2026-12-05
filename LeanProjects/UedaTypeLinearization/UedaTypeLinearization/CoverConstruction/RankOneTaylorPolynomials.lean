module

public import UedaTypeLinearization.CoverConstruction.FirstNeighbourhoodAtlas

/-! Actual Taylor coefficients in the polynomial shape required by the
inherited estimates: homogeneous degrees m+2 for transitions and m+1
for coefficient sections, with the inherited Hilbert coefficient norm. -/

@[expose] public section
open Set Metric Filter
open scoped Topology Manifold ContDiff
namespace Ueda.Transverse
noncomputable section
set_option backward.isDefEq.respectTransparency false

def homogeneousPolynomial {α : Type} (n : ℕ) (a : ℂ) : α → MvPolynomial (Fin 1) ℂ :=
  fun _ => MvPolynomial.monomial (Finsupp.single 0 n) a

theorem homogeneousPolynomial_degree {α : Type} (n : ℕ) (a : ℂ) :
    VectorHomogeneous n (homogeneousPolynomial (α := α) n a) := by
  intro o d hd
  by_cases h : Finsupp.single (0 : Fin 1) n = d
  · rw [← h, Finsupp.degree_single]
  · exact (hd (by simp [homogeneousPolynomial, MvPolynomial.coeff_monomial, h])).elim

theorem homogeneousPolynomial_coefficient_bound {α : Type} [Fintype α] [Nonempty α] [Subsingleton α]
    (n : ℕ) (a : ℂ) (d : Fin 1 →₀ ℕ) :
    ‖coefficientVector (homogeneousPolynomial (α := α) n a) d‖ ≤ ‖a‖ := by
  letI : Unique α := { default := Classical.choice ‹Nonempty α›, uniq b := Subsingleton.elim b _ }
  rw [EuclideanSpace.norm_eq]
  by_cases h : Finsupp.single (0 : Fin 1) n = d
  · simp [coefficientVector, homogeneousPolynomial, MvPolynomial.coeff_monomial, h]
  · simp [coefficientVector, homogeneousPolynomial, MvPolynomial.coeff_monomial, h]

end
end Ueda.Transverse
namespace Ueda.Geometry.FramedMixedCover
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X Λ J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {C : Set X} {p : J → X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a))}
  {A : Conormal.FramedAuxiliaryCover C p V hV frames K} (G : FramedMixedCover A)

def transitionPolynomial (T : Λ → Λ → X → ℂ) (j : ↥G.regularSet) (k : G.Index)
    (x : X) (m : ℕ) : Fin 1 → MvPolynomial (Fin 1) ℂ :=
  Transverse.homogeneousPolynomial (m + 2) (G.transitionHigherCoefficient T j k x m)

theorem transitionPolynomial_homogeneous (T : Λ → Λ → X → ℂ) (j : ↥G.regularSet)
    (k : G.Index) (x : X) (m : ℕ) :
    VectorHomogeneous (m + 2) (G.transitionPolynomial T j k x m) :=
  Transverse.homogeneousPolynomial_degree _ _

/-- Exactly the transition_cauchy polynomial-norm shape of the inherited
OriginalCoefficientTaylorData, with P constructed from actual derivatives. -/
theorem transitionPolynomial_cauchy (T : Λ → Λ → X → ℂ)
    (hunit : ∀ a b x, x ∈ V a ∩ V b → ‖T a b x‖ = 1)
    (j : ↥G.regularSet) (k : G.Index) {x : X}
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k)
    {B : ℝ} (hB : ∀ y ∈ G.domain k, ‖G.func k y‖ ≤ B) (m : ℕ)
    (d : Fin 1 →₀ ℕ) :
    ‖coefficientVector (G.transitionPolynomial T j k x m) d‖ ≤
      (B + G.eta) / G.eta ^ (m + 2) :=
  (Transverse.homogeneousPolynomial_coefficient_bound _ _ d).trans
    (G.transitionHigherCoefficient_bound T hunit j k hx hB m)

def coefficientPolynomial (j : ↥G.regularSet) (x : X) (f : X → ℂ)
    (t : ℂ) (q m : ℕ) : (Fin 1 × (Fin q → Fin 1)) → MvPolynomial (Fin 1) ℂ :=
  Transverse.homogeneousPolynomial (m + 1)
    (G.transverseCoefficient j x (fun y => tensorWeight t q * f y) (m + 1))

theorem coefficientPolynomial_homogeneous (j : ↥G.regularSet) (x : X) (f : X → ℂ)
    (t : ℂ) (q m : ℕ) : VectorHomogeneous (m + 1) (G.coefficientPolynomial j x f t q m) :=
  Transverse.homogeneousPolynomial_degree _ _

/-- Exactly the target Hilbert coefficient bound at degree m+1, with no
factor depending on q. The remaining germ-ring residual is not postulated. -/
theorem coefficientPolynomial_cauchy (j : ↥G.regularSet) (k : G.Index) {x : X}
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k)
    {f : X → ℂ} (hf : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ f (G.domain k))
    {B : ℝ} (hB : ∀ y ∈ G.domain k, ‖f y‖ ≤ B) {t : ℂ} (ht : ‖t‖ = 1)
    (q m : ℕ) (d : Fin 1 →₀ ℕ) :
    ‖coefficientVector (G.coefficientPolynomial j x f t q m) d‖ ≤ B / G.eta ^ (m + 1) :=
  (Transverse.homogeneousPolynomial_coefficient_bound _ _ d).trans
    (G.transported_coefficient_bound j k hx hf hB ht q (m + 1))

end
end Ueda.Geometry.FramedMixedCover
