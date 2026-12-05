module

public import UedaTypeLinearization.CoverConstruction.GeometricMixedCover

/-! Input atlas for the prescribed flat conormal structure, and the
resulting same-cover data. This atlas is a hypothesis describing the
given geometric structure, not a newly accepted background existence
theorem for a flat structure or a prepared cover. -/

@[expose] public section
open Set Metric Filter
open scoped Topology Manifold ContDiff
namespace Ueda.Geometry
noncomputable section
variable {X Λ J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

/-- The prescribed frames are sections of the actual locally represented
I/I² sheaf. The transitions are U(1)-valued LOCALLY CONSTANT FUNCTIONS on
ambient overlaps, with pointwise cocycle laws. Disconnected overlaps are
permitted. Comparison with a separately implemented O_C-module sheaf is
not asserted just by defining this record. -/
structure PrescribedFlatConormalAtlas (C : Set X) (Λ : Type) where
  domain : Λ → Set X
  isOpen : ∀ a, IsOpen (domain a)
  covers : C ⊆ ⋃ a, domain a
  frame : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (domain a) (isOpen a))
  transition : Λ → Λ → X → ℂ
  locally_constant : ∀ a b, IsLocallyConstant (fun x : ↥(domain a ∩ domain b) => transition a b x)
  unit_norm : ∀ a b x, x ∈ domain a ∩ domain b → ‖transition a b x‖ = 1
  diagonal : ∀ a x, x ∈ domain a → transition a a x = 1
  cocycle : ∀ a b c x, x ∈ domain a ∩ domain b ∩ domain c →
    transition a b x * transition b c x = transition a c x
  frame_transition : ∀ a b x (hx : x ∈ C ∩ (domain a ∩ domain b)),
    (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C x)
      (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({x} : Set X) (transition a b x))) •
        (frame b).atPoint ⟨⟨x, hx.1⟩, hx.2.2⟩ 1 =
      (frame a).atPoint ⟨⟨x, hx.1⟩, hx.2.1⟩ 1

namespace PrescribedFlatConormalAtlas
variable [T2Space X] {C : Set X} (P : PrescribedFlatConormalAtlas C Λ)

/-- There is no input finite singular set, auxiliary defining system,
adapted chart, mixed cover, common radius, generation or first-order
error. These are all constructed downstream of the listed local facts. -/
theorem exists_mixedCover
    (hStein : Background.PolydiscSteinExtension)
    (hPrep : Background.PlaneWeierstrassPreparation)
    (hSimple : Background.ReducedWeierstrassSimpleFibres)
    (hAna : Background.PlaneHolomorphicAnalytic)
    (hCartier : Background.ReducedCurveLocalEquations X)
    (hRed : Background.ReducedCurveGeneratorsReduced X)
    (hSing : Background.ReducedCurveSingularLocus X)
    (hJac : Background.RegularCurveGeneratorDerivative X)
    (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C) :
    letI : Fintype ↥(singularSet C) := singularFintype hSing hC hcompact
    ∃ t : Finset (Σ a : Λ, ↥(C ∩ P.domain a)),
      ∃ A : Conormal.FramedAuxiliaryCover C (fun p : singularSet C => (p : X))
        P.domain P.isOpen P.frame (↥(singularSet C) ⊕ ↥t), Nonempty (FramedMixedCover A) :=
  exists_geometric_framedMixedCover hStein hPrep hSimple hAna hCartier hRed hSing hJac
    C hC hcompact P.domain P.isOpen P.covers P.frame

variable [Fintype J] {p : J → X}
  {A : Conormal.FramedAuxiliaryCover C p P.domain P.isOpen P.frame K} (G : FramedMixedCover A)

def transitionOn (i j : G.Index) (x : X) : ℂ := P.transition (G.source i) (G.source j) x

theorem mixed_type_one :
    HasType (fixedSectionStalkCover 𝓘(ℂ, ℂ × ℂ) C G.domain G.isOpen
      (G.matrixTransition P.transition)) 1
      (sectionPolynomialSystem C G.domain G.isOpen (G.matrixTransition P.transition)
        G.tuple G.tuple_holomorphic) := G.hasType_one P.transition P.frame_transition

theorem mixed_transition_law : CenterTransitionLaw G.domain (G.matrixTransition P.transition) :=
  G.centerTransitionLaw P.transition P.locally_constant P.cocycle

theorem mixed_unitary_locally_constant (i j : G.Index) :
    IsLocallyConstant (fun x : ↥(G.domain i ∩ G.domain j) => P.transitionOn G i j x) ∧
      ∀ x ∈ G.domain i ∩ G.domain j, ‖P.transitionOn G i j x‖ = 1 :=
  ⟨G.transition_locally_constant P.transition P.locally_constant i j,
    G.transition_unit_norm P.transition P.unit_norm i j⟩

theorem mixed_torsion (m : ℕ)
    (hroot : ∀ a b x, x ∈ P.domain a ∩ P.domain b → (P.transition a b x) ^ m = 1)
    (i j : G.Index) (x : X) (hx : x ∈ G.domain i ∩ G.domain j) :
    (P.transitionOn G i j x) ^ m = 1 := G.transition_root P.transition m hroot i j x hx

/-- One positive extension constant works for every degree, simultaneously
with this cover's positive common transverse testing radius. -/
theorem mixed_uniform_extension_and_radius :
    1 ≤ G.family.traced.family.bound ∧ 0 < G.eta ∧
      (∀ q : ℕ, DegreePolynomialExtension (ι := Fin 1) 𝓘(ℂ, ℂ × ℂ) C G.domain
        G.mixed.regular G.mixed.retraction q G.family.traced.family.bound) ∧
      ∀ (j : ↥G.regularSet) (i : G.Index) (x : X),
        x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star i →
        ∀ w ∈ closedBall (0 : ℂ) G.eta,
          j.val.product.chart.symm ((j.val.product.chart x).1, w) ∈
            G.domain (Sum.inr j) ∩ G.domain i :=
  ⟨G.family.traced.family.one_le_bound, G.eta_pos, G.degreeExtension, G.all_target_testing⟩

end PrescribedFlatConormalAtlas
end
end Ueda.Geometry
