module

public import UedaTypeLinearization.CoverConstruction.ScalarCechBounds

/-! The same prescribed coefficient sheaf now supplies subordinate local
laws, compact-flat parallelism, flat leading lifts, and the exact bridge
from function-valued Cech estimates. Compact norm rigidity is an explicit
classical premise; connected chart traces and the quantitative analytic
estimate are visible inputs. No complete PreparedCover is asserted. -/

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
  (hframe : ∀ a b x (hx : x ∈ C ∩ (V a ∩ V b)),
    (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C x)
      (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({x} : Set X) (T a b x))) •
        (frames b).atPoint ⟨⟨x, hx.1⟩, hx.2.2⟩ 1 =
      (frames a).atPoint ⟨⟨x, hx.1⟩, hx.2.1⟩ 1)
  (hunit : ∀ a b x, x ∈ V a ∩ V b → ‖T a b x‖ = 1)
  (hT : CenterTransitionLaw G.domain (G.matrixTransition T))

theorem coefficientFunctionRealization (q : ℕ) :
    RankOne.FunctionRealization (G.polynomialFrameSheaf T hframe hunit q) := by
  intro j a ha
  change ∃ s : TwistedGraded.Section (E := ℂ × ℂ) C q (centerOpen C (G.domain j) (G.isOpen j)),
    EqOn (fun x => RankOne.scalarCoefficient q
      (TwistedGraded.polynomialCoordinates (G.gradedGenerator j) q _ le_rfl s x)) a (C ∩ G.domain j)
  have h := TwistedGraded.coefficient_functions_surjective (G.gradedGenerator j) q
    (centerOpen C (G.domain j) (G.isOpen j)) le_rfl a
    (by simpa only [ambientCenterRegion_centerOpen] using ha)
  rw [ambientCenterRegion_centerOpen] at h
  exact h

theorem subordinateFunctionRealization {L : Type} (W : L → Set X) (hW : ∀ a, IsOpen (W a))
    (ρ : L → G.Index) (hWV : ∀ a, W a ⊆ G.domain (ρ a)) (q : ℕ) :
    RankOne.FunctionRealization ((G.polynomialFrameSheaf T hframe hunit q).refine W hW ρ hWV) := by
  intro j a ha
  change ∃ s : TwistedGraded.Section (E := ℂ × ℂ) C q (centerOpen C (W j) (hW j)),
    EqOn (fun x => RankOne.scalarCoefficient q
      (TwistedGraded.polynomialCoordinates (G.gradedGenerator (ρ j)) q _
        (fun _ hx => hWV j hx) s x)) a (C ∩ W j)
  have h := TwistedGraded.coefficient_functions_surjective (G.gradedGenerator (ρ j)) q
    (centerOpen C (W j) (hW j)) (fun _ hx => hWV j hx) a
    (by simpa only [ambientCenterRegion_centerOpen] using ha)
  simpa only [ambientCenterRegion_centerOpen] using h

variable (hmax : Background.CompactReducedNormRigidity X)
  (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C)

include hmax hC hcompact in
theorem globalCoefficient_locallyConstant (q : ℕ)
    (σ : (TwistedGraded.sectionSheaf (E := ℂ × ℂ) C q).Section ⊤) :
    ∀ j, IsLocallyConstant (fun x : ↥(C ∩ G.domain j) =>
      RankOne.globalScalar (G.polynomialFrameSheaf T hframe hunit q) σ j x) :=
  RankOne.globalScalar_locallyConstant (G.polynomialFrameSheaf T hframe hunit q)
    hmax hC hcompact G.covers σ

include hmax hC hcompact in
theorem globalCoefficient_constants (hconn : ∀ j, IsPreconnected (C ∩ G.domain j)) (q : ℕ) :
    GlobalParallelSectionConstants 𝓘(ℂ, ℂ × ℂ) G.domain G.isOpen
      (TwistedGraded.sectionSheaf (E := ℂ × ℂ) C q) q (G.polynomialFrameSheaf T hframe hunit q) :=
  RankOne.globalParallelConstants (G.polynomialFrameSheaf T hframe hunit q)
    hmax hC hcompact G.covers hconn

def classicalCoefficientCover (hconn : ∀ j, IsPreconnected (C ∩ G.domain j)) :
    ClassicalCoefficientCover 𝓘(ℂ, ℂ × ℂ) G.domain G.isOpen (G.matrixTransition T) hT
      (TwistedGraded.sectionSheaf (E := ℂ × ℂ) C)
      (fun q _ => G.coherentGradedPrincipal T hframe hT q)
      (sectionPolynomialSystem C G.domain G.isOpen (G.matrixTransition T) G.tuple G.tuple_holomorphic)
      (G.originalSection_inIdeal T) where
  steinPower := G.subordinateSteinPower G.domain G.isOpen id (fun _ => Subset.rfl)
  charts q _ := (G.polynomialFrameSheaf T hframe hunit q).toSectionCharts
  evaluate q _ := G.principalPolynomialEvaluation T hframe hunit hT q
  globalParallel q _ := globalParallelPolynomialLaw_of_constants 𝓘(ℂ, ℂ × ℂ)
    G.domain G.isOpen (G.matrixTransition T) (TwistedGraded.sectionSheaf C q) q
    (G.polynomialFrameSheaf T hframe hunit q) (G.unitaryTransition_matches T hunit)
    (G.globalCoefficient_constants T hframe hunit hmax hC hcompact hconn q)

include hframe hunit hT hmax hC hcompact in
theorem flatLeadingLifts (hconn : ∀ j, IsPreconnected (C ∩ G.domain j)) :
    FlatLeadingLifts (fixedSectionStalkCover 𝓘(ℂ, ℂ × ℂ) C G.domain G.isOpen (G.matrixTransition T))
      (sectionPolynomialSystem C G.domain G.isOpen (G.matrixTransition T) G.tuple G.tuple_holomorphic) :=
  ClassicalCoefficientCover.flat 𝓘(ℂ, ℂ × ℂ) G.domain G.isOpen (G.matrixTransition T)
    (G.classicalCoefficientCover T hframe hunit hT hmax hC hcompact hconn)
    (fun x => mem_iUnion.mp (G.covers x.property))

def subordinateClassicalCoefficientCover {L : Type} (W : L → Set X) (hW : ∀ a, IsOpen (W a))
    (ρ : L → G.Index) (hWV : ∀ a, W a ⊆ G.domain (ρ a))
    (hcover : C ⊆ ⋃ a, W a) (hconn : ∀ a, IsPreconnected (C ∩ W a)) :
    ClassicalCoefficientCover 𝓘(ℂ, ℂ × ℂ) W hW
      (refinedSectionStalkTransition C G.domain W ρ hWV (G.matrixTransition T))
      (CenterTransitionLaw.refine G.domain W ρ hWV (G.matrixTransition T) hT)
      (TwistedGraded.sectionSheaf (E := ℂ × ℂ) C)
      (fun q _ => (G.coherentGradedPrincipal T hframe hT q).refine
        G.domain W G.isOpen hW ρ hWV (G.matrixTransition T))
      ((fixedSectionStalkPullback 𝓘(ℂ, ℂ × ℂ) C G.domain W G.isOpen hW ρ hWV
        (G.matrixTransition T)).system
          (sectionPolynomialSystem C G.domain G.isOpen (G.matrixTransition T) G.tuple G.tuple_holomorphic))
      ((fixedSectionStalkPullback 𝓘(ℂ, ℂ × ℂ) C G.domain W G.isOpen hW ρ hWV
        (G.matrixTransition T)).system_inIdeal _ (G.originalSection_inIdeal T)) where
  steinPower := G.subordinateSteinPower W hW ρ hWV
  charts q _ := ((G.polynomialFrameSheaf T hframe hunit q).refine W hW ρ hWV).toSectionCharts
  evaluate q _ := G.subordinatePrincipalPolynomialEvaluation T W hW ρ hWV hframe hunit hT q
  globalParallel q _ := globalParallelPolynomialLaw_of_constants 𝓘(ℂ, ℂ × ℂ) W hW _
    (TwistedGraded.sectionSheaf C q) q ((G.polynomialFrameSheaf T hframe hunit q).refine W hW ρ hWV)
    (fun a b x => G.unitaryTransition_matches T hunit (ρ a) (ρ b)
      (refinedStalkPoint C G.domain W ρ hWV a b x))
    (RankOne.globalParallelConstants ((G.polynomialFrameSheaf T hframe hunit q).refine W hW ρ hWV)
      hmax hC hcompact hcover hconn)

theorem boundedCechPrimitives (q : ℕ) (Kq : ℝ)
    (hestimate : FunctionCechEstimate (E := ℂ × ℂ) C G.domain
      (fun j k x => RankOne.phase (G.unitaryTransition T hunit j k x) q) Kq) :
    ∀ g B, 0 ≤ B →
      (G.polynomialFrameSheaf T hframe hunit q).toOverlapCoordinates.Bounded (fun j => C ∩ G.domain j) g B →
      CechCoboundary (TwistedGraded.sectionSheaf C q) (fun j => centerOpen C (G.domain j) (G.isOpen j)) g →
      ∃ b, IsCechPrimitive (TwistedGraded.sectionSheaf C q)
        (fun j => centerOpen C (G.domain j) (G.isOpen j)) g b ∧
        (G.polynomialFrameSheaf T hframe hunit q).toSectionCharts.Bounded b (Kq * B) :=
  RankOne.bounded_primitive_of_function_estimate (G.polynomialFrameSheaf T hframe hunit q)
    (G.coefficientFunctionRealization T hframe hunit q) Kq hestimate

theorem correction_scalar_weight (n : ℕ) (j k : G.Index) (x : X)
    (hx : x ∈ G.domain j ∩ G.domain k) :
    RankOne.phase (G.unitaryTransition T hunit j k x) (n + 2) =
      (T (G.source j) (G.source k) x)⁻¹ ^ (n + 1) := by
  rw [RankOne.correction_phase, G.unitaryTransition_entry T hunit j k x hx]

end
end Ueda.Geometry.FramedMixedCover
