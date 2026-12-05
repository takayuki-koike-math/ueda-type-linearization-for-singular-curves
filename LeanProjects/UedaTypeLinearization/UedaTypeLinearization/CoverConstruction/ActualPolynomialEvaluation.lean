module

public import UedaTypeLinearization.CoverConstruction.ActualPrincipalCompatibility

/-! Evaluation of every actual ambient homogeneous coefficient family in
the original defining equation agrees with the constructed sheaf frame.
This proves PrincipalPolynomialEvaluation, including at singular charts. -/

@[expose] public section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff BigOperators
namespace Ueda
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

theorem homogeneousGermPolynomial_rank_one
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {S : Set X}
    (q : ℕ) (P : X → MvPolynomial (Fin 1) ℂ)
    (hP : ∀ d, ∀ᶠ x in 𝓝ˢ S, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun p => (P p).coeff d) x) :
    homogeneousGermPolynomial 𝓘(ℂ, E) q P hP =
      MvPolynomial.monomial (Finsupp.single 0 q)
        (HolomorphicAlong.ofFun 𝓘(ℂ, E) (fun x => (P x).coeff (Finsupp.single 0 q))
          (hP (Finsupp.single 0 q))) := by
  apply MvPolynomial.ext
  intro d
  rw [homogeneousGermPolynomial_coeff]
  by_cases he : Finsupp.single (0 : Fin 1) q = d
  · subst d
    simp only [Finsupp.degree_single, ite_true, MvPolynomial.coeff_monomial]
  · have hd : d.degree ≠ q := by
      intro hd
      apply he
      rw [Transverse.degree_eq_zero_index] at hd
      rw [Finsupp.unique_single d]
      simpa using hd.symm
    simp only [if_neg hd, MvPolynomial.coeff_monomial, if_neg he]

namespace Geometry.FramedMixedCover
variable {X Λ J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {C : Set X} {p : J → X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a))}
  {A : Conormal.FramedAuxiliaryCover C p V hV frames K} (G : FramedMixedCover A)
  (T : Λ → Λ → X → ℂ)

theorem originalSection_inIdeal :
    InIdeal (fixedSectionStalkCover 𝓘(ℂ, ℂ × ℂ) C G.domain G.isOpen (G.matrixTransition T))
      (sectionPolynomialSystem C G.domain G.isOpen (G.matrixTransition T) G.tuple G.tuple_holomorphic) := by
  intro j i
  change sectionPolynomialSystem C G.domain G.isOpen (G.matrixTransition T)
    G.tuple G.tuple_holomorphic j i ∈ sectionCenterIdeal 𝓘(ℂ, ℂ × ℂ) C (G.domain j)
  rw [G.definingSection_eq_tuple, mem_sectionCenterIdeal]
  intro x hx
  exact (G.zero_iff j x hx.2).mpr hx.1

theorem evaluatedPolynomial_point_factor (q : ℕ)
    (F : AmbientPolynomialFamily (ι := Fin 1) 𝓘(ℂ, ℂ × ℂ) G.domain q)
    (j : G.Index) (x : X) (hx : x ∈ C ∩ G.domain j) :
    sectionPointRestriction 𝓘(ℂ, ℂ × ℂ) (G.domain j) x hx.2
      (Eval (fixedSectionStalkCover 𝓘(ℂ, ℂ × ℂ) C G.domain G.isOpen (G.matrixTransition T))
        (F.toSectionPolynomial C G.isOpen (G.matrixTransition T))
        (sectionPolynomialSystem C G.domain G.isOpen (G.matrixTransition T) G.tuple G.tuple_holomorphic) j 0) =
      Main.scalarPointGerm (G.domain j) (G.isOpen j)
        (fun y => (F.polynomial j y 0).coeff (Finsupp.single 0 q))
        (F.holomorphic j 0 (Finsupp.single 0 q)) x hx.2 *
          (G.definingGerm j x hx : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) {x}) ^ q := by
  simp only [Eval, AmbientPolynomialFamily.toSectionPolynomial, Theorem38.polynomialWords_eval]
  rw [homogeneousGermPolynomial_rank_one, ← MvPolynomial.C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    G.definingSection_eq_tuple]
  erw [MvPolynomial.eval_C]
  rfl

variable
  (hframe : ∀ a b x (hx : x ∈ C ∩ (V a ∩ V b)),
    (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C x)
      (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({x} : Set X) (T a b x))) •
        (frames b).atPoint ⟨⟨x, hx.1⟩, hx.2.2⟩ 1 =
      (frames a).atPoint ⟨⟨x, hx.1⟩, hx.2.1⟩ 1)
  (hunit : ∀ a b x, x ∈ V a ∩ V b → ‖T a b x‖ = 1)
  (hT : CenterTransitionLaw G.domain (G.matrixTransition T))

/-- Universal monomial evaluation for the actual ambient coefficient
functions, on all original charts and all degrees, singular charts included. -/
theorem principalPolynomialEvaluation (q : ℕ) :
    PrincipalPolynomialEvaluation 𝓘(ℂ, ℂ × ℂ) G.domain G.isOpen (G.matrixTransition T)
      (TwistedGraded.sectionSheaf (E := ℂ × ℂ) C q) q
      (G.polynomialFrameSheaf T hframe hunit q).toSectionCharts
      (G.coherentGradedPrincipal T hframe hT q)
      (sectionPolynomialSystem C G.domain G.isOpen (G.matrixTransition T) G.tuple G.tuple_holomorphic)
      (G.originalSection_inIdeal T) := by
  intro F j x hx
  let f := coherentChartSection G.domain G.isOpen j _ le_rfl q
    (Eval (fixedSectionStalkCover 𝓘(ℂ, ℂ × ℂ) C G.domain G.isOpen (G.matrixTransition T))
      (F.toSectionPolynomial C G.isOpen (G.matrixTransition T))
      (sectionPolynomialSystem C G.domain G.isOpen (G.matrixTransition T)
        G.tuple G.tuple_holomorphic) j)
    (by
      intro a
      simpa only [Pi.zero_apply, sub_zero, fixedSectionStalkCover] using
        (eval_mem_order _ _ _ (homogeneous_degree_atLeast _ _ _
          (F.toSectionPolynomial_homogeneous C G.isOpen (G.matrixTransition T))) _
            (G.originalSection_inIdeal T) j a))
  change TwistedGraded.polynomialCoordinates (G.gradedGenerator j) q _ le_rfl
    (TwistedGraded.principal (G.gradedGenerator j) q _ le_rfl f) x = F.polynomial j x
  rw [RankOne.homogeneous_reconstruct q (F.polynomial j x) (F.homogeneous j x)]
  change Transverse.homogeneousPolynomial q
    (Conormal.scalarFunction C _ (TwistedGraded.coefficientEquiv (G.gradedGenerator j) q _ le_rfl
      (TwistedGraded.principal (G.gradedGenerator j) q _ le_rfl _)) x) = _
  rw [TwistedGraded.coefficientEquiv_principal]
  rw [Conormal.scalarFunction_at C _ _ ⟨⟨x, hx.1⟩, hx.2⟩]
  apply congrArg (Transverse.homogeneousPolynomial q)
  let a := Main.scalarPointGerm (G.domain j) (G.isOpen j)
    (fun y => (F.polynomial j y 0).coeff (Finsupp.single 0 q))
    (F.holomorphic j 0 (Finsupp.single 0 q)) x hx.2
  have he : (GradedGerm.principalSection C q _ f).val ⟨⟨x, hx.1⟩, hx.2⟩ =
      (G.gradedGenerator j).frame q ⟨x, hx.1⟩ hx.2
        (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C x) a) := by
    change Graded.mk _ q ⟨_, _⟩ = Graded.mk _ q ⟨_, _⟩
    congr 1
    apply Subtype.ext
    exact G.evaluatedPolynomial_point_factor T q F j x hx
  change Conormal.pointValue C ⟨x, hx.1⟩
    (((G.gradedGenerator j).frame q ⟨x, hx.1⟩ hx.2).symm _) = _
  erw [he]
  rw [LinearEquiv.symm_apply_apply]
  change holomorphicValue 𝓘(ℂ, ℂ × ℂ) x (by simp) a =
    (F.polynomial j x 0).coeff (Finsupp.single 0 q)
  exact holomorphicValue_representative 𝓘(ℂ, ℂ × ℂ) a
    (fun y => (F.polynomial j y 0).coeff (Finsupp.single 0 q)) rfl x (by simp)

end Geometry.FramedMixedCover
end
end Ueda
