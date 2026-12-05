module

public import UedaTypeLinearization.CoverConstruction.PrincipalPowerReflection

/-! Universal coefficient evaluation on arbitrary open subordinate covers,
using the actual restriction of the original defining system. -/

@[expose] public section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff
namespace Ueda.Geometry.FramedMixedCover
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {X Λ J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {C : Set X} {p : J → X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a))}
  {A : Conormal.FramedAuxiliaryCover C p V hV frames K} (G : FramedMixedCover A)
  (T : Λ → Λ → X → ℂ)
  {L : Type} (W : L → Set X) (hW : ∀ a, IsOpen (W a))
  (ρ : L → G.Index) (hWV : ∀ a, W a ⊆ G.domain (ρ a))

theorem subordinate_evaluatedPolynomial_point_factor (q : ℕ)
    (F : AmbientPolynomialFamily (ι := Fin 1) 𝓘(ℂ, ℂ × ℂ) W q)
    (j : L) (x : X) (hx : x ∈ C ∩ W j) :
    sectionPointRestriction 𝓘(ℂ, ℂ × ℂ) (W j) x hx.2
      (Eval (fixedSectionStalkCover 𝓘(ℂ, ℂ × ℂ) C W hW
        (refinedSectionStalkTransition C G.domain W ρ hWV (G.matrixTransition T)))
        (F.toSectionPolynomial C hW _)
        ((fixedSectionStalkPullback 𝓘(ℂ, ℂ × ℂ) C G.domain W G.isOpen hW ρ hWV
          (G.matrixTransition T)).system
            (sectionPolynomialSystem C G.domain G.isOpen (G.matrixTransition T)
              G.tuple G.tuple_holomorphic)) j 0) =
      Main.scalarPointGerm (W j) (hW j)
        (fun y => (F.polynomial j y 0).coeff (Finsupp.single 0 q))
        (F.holomorphic j 0 (Finsupp.single 0 q)) x hx.2 *
          (G.definingGerm (ρ j) x ⟨hx.1, hWV j hx.2⟩ : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) {x}) ^ q := by
  simp only [Eval, AmbientPolynomialFamily.toSectionPolynomial, Theorem38.polynomialWords_eval]
  rw [homogeneousGermPolynomial_rank_one, ← MvPolynomial.C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
  erw [MvPolynomial.eval_C]
  change _ * sectionPointRestriction 𝓘(ℂ, ℂ × ℂ) (W j) x hx.2
    (holomorphicRestriction 𝓘(ℂ, ℂ × ℂ) (hWV j)
      (sectionPolynomialSystem C G.domain G.isOpen (G.matrixTransition T)
        G.tuple G.tuple_holomorphic (ρ j) 0)) ^ q = _
  rw [G.definingSection_eq_tuple]
  rfl

variable
  (hframe : ∀ a b x (hx : x ∈ C ∩ (V a ∩ V b)),
    (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C x)
      (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({x} : Set X) (T a b x))) •
        (frames b).atPoint ⟨⟨x, hx.1⟩, hx.2.2⟩ 1 =
      (frames a).atPoint ⟨⟨x, hx.1⟩, hx.2.1⟩ 1)
  (hunit : ∀ a b x, x ∈ V a ∩ V b → ‖T a b x‖ = 1)
  (hT : CenterTransitionLaw G.domain (G.matrixTransition T))

theorem subordinatePrincipalPolynomialEvaluation (q : ℕ) :
    PrincipalPolynomialEvaluation 𝓘(ℂ, ℂ × ℂ) W hW
      (refinedSectionStalkTransition C G.domain W ρ hWV (G.matrixTransition T))
      (TwistedGraded.sectionSheaf (E := ℂ × ℂ) C q) q
      ((G.polynomialFrameSheaf T hframe hunit q).refine W hW ρ hWV).toSectionCharts
      ((G.coherentGradedPrincipal T hframe hT q).refine G.domain W G.isOpen hW ρ hWV (G.matrixTransition T))
      ((fixedSectionStalkPullback 𝓘(ℂ, ℂ × ℂ) C G.domain W G.isOpen hW ρ hWV
        (G.matrixTransition T)).system
          (sectionPolynomialSystem C G.domain G.isOpen (G.matrixTransition T)
            G.tuple G.tuple_holomorphic))
      ((fixedSectionStalkPullback 𝓘(ℂ, ℂ × ℂ) C G.domain W G.isOpen hW ρ hWV
        (G.matrixTransition T)).system_inIdeal _ (G.originalSection_inIdeal T)) := by
  intro F j x hx
  let t := refinedSectionStalkTransition C G.domain W ρ hWV (G.matrixTransition T)
  let s := (fixedSectionStalkPullback 𝓘(ℂ, ℂ × ℂ) C G.domain W G.isOpen hW ρ hWV
    (G.matrixTransition T)).system
      (sectionPolynomialSystem C G.domain G.isOpen (G.matrixTransition T)
        G.tuple G.tuple_holomorphic)
  have hs : InIdeal (fixedSectionStalkCover 𝓘(ℂ, ℂ × ℂ) C W hW t) s :=
    (fixedSectionStalkPullback 𝓘(ℂ, ℂ × ℂ) C G.domain W G.isOpen hW ρ hWV
      (G.matrixTransition T)).system_inIdeal _ (G.originalSection_inIdeal T)
  let f := coherentChartSection W hW j _ le_rfl q
    (Eval (fixedSectionStalkCover 𝓘(ℂ, ℂ × ℂ) C W hW t)
      (F.toSectionPolynomial C hW t) s j)
    (by
      intro a
      simpa only [Pi.zero_apply, sub_zero, fixedSectionStalkCover] using
        (eval_mem_order _ _ _ (homogeneous_degree_atLeast _ _ _
          (F.toSectionPolynomial_homogeneous C hW t)) _ hs j a))
  let hj : centerOpen C (W j) (hW j) ≤ (G.gradedGenerator (ρ j)).region := fun _ hx => hWV j hx
  change TwistedGraded.polynomialCoordinates (G.gradedGenerator (ρ j)) q _ hj
    (TwistedGraded.principal (G.gradedGenerator (ρ j)) q _ hj f) x = F.polynomial j x
  rw [RankOne.homogeneous_reconstruct q (F.polynomial j x) (F.homogeneous j x)]
  change Transverse.homogeneousPolynomial q
    (Conormal.scalarFunction C _ (TwistedGraded.coefficientEquiv (G.gradedGenerator (ρ j)) q _ hj
      (TwistedGraded.principal (G.gradedGenerator (ρ j)) q _ hj _)) x) = _
  rw [TwistedGraded.coefficientEquiv_principal]
  rw [Conormal.scalarFunction_at C _ _ ⟨⟨x, hx.1⟩, hx.2⟩]
  apply congrArg (Transverse.homogeneousPolynomial q)
  let a := Main.scalarPointGerm (W j) (hW j)
    (fun y => (F.polynomial j y 0).coeff (Finsupp.single 0 q))
    (F.holomorphic j 0 (Finsupp.single 0 q)) x hx.2
  have he : (GradedGerm.principalSection C q _ f).val ⟨⟨x, hx.1⟩, hx.2⟩ =
      (G.gradedGenerator (ρ j)).frame q ⟨x, hx.1⟩ (hWV j hx.2)
        (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C x) a) := by
    change Graded.mk _ q ⟨_, _⟩ = Graded.mk _ q ⟨_, _⟩
    congr 1
    apply Subtype.ext
    exact G.subordinate_evaluatedPolynomial_point_factor T W hW ρ hWV q F j x hx
  change Conormal.pointValue C ⟨x, hx.1⟩
    (((G.gradedGenerator (ρ j)).frame q ⟨x, hx.1⟩ (hWV j hx.2)).symm _) = _
  erw [he]
  rw [LinearEquiv.symm_apply_apply]
  change holomorphicValue 𝓘(ℂ, ℂ × ℂ) x (by simp) a =
    (F.polynomial j x 0).coeff (Finsupp.single 0 q)
  exact holomorphicValue_representative 𝓘(ℂ, ℂ × ℂ) a
    (fun y => (F.polynomial j y 0).coeff (Finsupp.single 0 q)) rfl x (by simp)

def subordinateCoefficientLaws (admissible : Set X → Prop) :
    ClassicalSubordinateCoefficientLaws 𝓘(ℂ, ℂ × ℂ) C G.domain G.isOpen
      (G.matrixTransition T) hT (TwistedGraded.sectionSheaf (E := ℂ × ℂ) C)
      (fun q _ => G.coherentGradedPrincipal T hframe hT q) (G.unitaryTransition T hunit)
      (fun q _ => G.polynomialFrameSheaf T hframe hunit q)
      (sectionPolynomialSystem C G.domain G.isOpen (G.matrixTransition T) G.tuple G.tuple_holomorphic)
      (G.originalSection_inIdeal T) admissible where
  steinPower W hW ρ hWV _ := G.subordinateSteinPower W hW ρ hWV
  monomial W hW ρ hWV q _ := G.subordinatePrincipalPolynomialEvaluation T W hW ρ hWV hframe hunit hT q

end
end Ueda.Geometry.FramedMixedCover
