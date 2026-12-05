module

public import UedaTypeLinearization.CoverConstruction.ConormalLinearComparison
public import UedaTypeLinearization.CoverConstruction.FramedTaylorFirstOrder

/-! Entry from prescribed frames in the conormal MODULE sheaf realized
inside the first infinitesimal neighbourhood. The linear sheaf comparison
transports these exact frames to the geometric construction. The resulting
Taylor data retain their specified transition functions and common radius. -/

@[expose] public section
open Set Metric Filter
open scoped Topology Manifold ContDiff
namespace Ueda.Geometry
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X Λ J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

structure PrescribedFirstNeighbourhoodAtlas (C : Set X) (Λ : Type) where
  domain : Λ → Set X
  isOpen : ∀ a, IsOpen (domain a)
  covers : C ⊆ ⋃ a, domain a
  frame : ∀ a, Conormal.FirstFrame (E := ℂ × ℂ) C (Conormal.centerOpen C (domain a) (isOpen a))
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

namespace PrescribedFirstNeighbourhoodAtlas
variable {C : Set X} (P : PrescribedFirstNeighbourhoodAtlas C Λ)

/-- The scalar transitions, domains and frame sections are retained. -/
def toConormal : PrescribedFlatConormalAtlas C Λ where
  domain := P.domain
  isOpen := P.isOpen
  covers := P.covers
  frame a := (P.frame a).toConormal
  transition := P.transition
  locally_constant := P.locally_constant
  unit_norm := P.unit_norm
  diagonal := P.diagonal
  cocycle := P.cocycle
  frame_transition a b x hx := by
    have h := congrArg (Conormal.firstPointEquiv (E := ℂ × ℂ) C ⟨x, hx.1⟩).symm
      (P.frame_transition a b x hx)
    rw [map_smul] at h
    exact h

@[simp] theorem toConormal_transition : P.toConormal.transition = P.transition := rfl

variable [T2Space X]

/-- End-to-end existence from the already registered classical geometric
backgrounds. No module comparison or Taylor background is added. -/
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
        P.domain P.isOpen P.toConormal.frame (↥(singularSet C) ⊕ ↥t), Nonempty (FramedMixedCover A) :=
  P.toConormal.exists_mixedCover hStein hPrep hSimple hAna hCartier hRed hSing hJac hC hcompact

variable [Fintype J] {p : J → X}
  {A : Conormal.FramedAuxiliaryCover C p P.domain P.isOpen P.toConormal.frame K}
  (G : FramedMixedCover A)

/-- The final equations induce the INPUT frame in the first-neighbourhood
module sheaf, not merely an unspecified isomorphic frame. -/
theorem induces_original_frame (i : G.Index) (x : X) (hx : x ∈ C ∩ G.domain i) :
    Conormal.firstPointEquiv C ⟨x, hx.1⟩
      (conormalClassOfFunction C (G.domain i) (G.isOpen i) (G.func i) (G.holomorphic i)
        (fun q hq => (G.zero_iff i q hq.2).mpr hq.1) x hx) =
      (P.frame (G.source i)).atPoint ⟨⟨x, hx.1⟩, G.subordinate i hx.2⟩ 1 := by
  rw [G.induces i x hx]
  exact (Conormal.firstPointEquiv C ⟨x, hx.1⟩).apply_symm_apply _

theorem transition_first_coefficients (j : ↥G.regularSet) (k : G.Index) {x : X}
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k) :
    G.transverseCoefficient j x (G.transitionError P.transition j k x) 0 = 0 ∧
      G.transverseCoefficient j x (G.transitionError P.transition j k x) 1 = 0 :=
  G.transitionError_first_coefficients P.transition P.toConormal.frame_transition j k hx

theorem transition_coefficient_bound (j : ↥G.regularSet) (k : G.Index) {x : X}
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k)
    {B : ℝ} (hB : ∀ y ∈ G.domain k, ‖G.func k y‖ ≤ B) (m : ℕ) :
    ‖G.transitionHigherCoefficient P.transition j k x m‖ ≤ (B + G.eta) / G.eta ^ (m + 2) :=
  G.transitionHigherCoefficient_bound P.transition P.unit_norm j k hx hB m

/-- The actual transition error is the convergent series starting in
degree two, with coefficients already bounded by transition_coefficient_bound. -/
theorem transition_hasSum_from_two (j : ↥G.regularSet) (k : G.Index) {x : X}
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k)
    {w : ℂ} (hw : w ∈ ball 0 G.eta) :
    HasSum (fun m => G.transitionHigherCoefficient P.transition j k x m * w ^ (m + 2))
      (P.transition (G.source (Sum.inr j)) (G.source k) x * G.func k (G.transverseSlice j x w) - w) := by
  have h := Transverse.hasSum_from_two
    ((G.transitionError_differentiable P.transition j k hx).mono ball_subset_closedBall) hw
    (P.transition_first_coefficients G j k hx).1 (P.transition_first_coefficients G j k hx).2
  change HasSum _ (P.transition _ _ x * G.func k (G.transverseSlice j x w) -
    G.func (Sum.inr j) (G.transverseSlice j x w)) at h
  rwa [G.transverseSlice_source j k hx (ball_subset_closedBall hw)] at h

end PrescribedFirstNeighbourhoodAtlas
end
end Ueda.Geometry
