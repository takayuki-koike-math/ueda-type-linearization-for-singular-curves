module

public import UedaTypeLinearization.Background.SmoothUedaEstimate

/-! Ordinary topological/Lie background, separate from LIT-001.
ANNS II.3.81 (constant sheaves), III.2.55 (local triangulation), and
the discussion preceding III.2.204, printed p. 549 (unitary characters,
finite-dimensional tori and Euclidean quotient metrics).
A cover selects the closed subgroup of characters trivial on each member.
Lie exponential naturality and local coordinates: Etingof, Lie Groups and
Lie Algebras, Theorems 3.13 and 7.5; MIT 18.117, Lecture 31,
compact abelian groups as vector spaces modulo lattices.
No singular Cech estimate, global distance lower bound, or correction
constant is part of any of these explicit premises. -/

@[expose] public section
open Set
open scoped Manifold ContDiff
namespace Ueda.Background
open Geometry Flat

/-- Classical unitary-character description, finite triangulation and
closed-subgroup theorem, restricted to bundles trivial on this finite cover.
The quotient topology in the conclusion is specified by transition values. -/
def CompactCurveFlatMetric (X : Type) [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] : Prop :=
  ∀ (C : Set X), ReducedAnalyticCurve C → IsCompact C →
    ∀ (J : Type) [Fintype J] (V : J → Set X), (∀ j, IsOpen (V j)) → (C ⊆ ⋃ j, V j) →
      Nonempty (EuclideanClassMetric (fun j => (Subtype.val : C → X) ⁻¹' V j))

/-- The smooth instance of the same ordinary character-group construction.
Coordinate discs trivialize every rank-one unitary local system. -/
def CompactRiemannFlatMetric (Y : Type) [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ∞ Y] [T2Space Y] : Prop :=
  CompactSpace Y →
    ∀ (J : Type) [Fintype J] (D : J → HolomorphicDisc Y), (∀ y, ∃ j, y ∈ (D j).domain) →
      Nonempty (EuclideanClassMetric (fun j => (D j).domain))

/-- Ordinary local linearization of continuous homomorphisms of compact
abelian Lie groups. The derivative need NOT be injective; this is proved
later from the actual normalization/refinement map. -/
def FlatHomExponential : Prop :=
  ∀ (Z Y J L : Type) [TopologicalSpace Z] [TopologicalSpace Y]
    (V : J → Set Z) (W : L → Set Y)
    (Q : EuclideanClassMetric V) (R : EuclideanClassMetric W),
    letI := Q.metric
    letI := R.metric
    ∀ f : Class V →* Class W, Continuous f →
      Nonempty (ExponentialPullbackData f
        (EuclideanSpace ℝ (Fin Q.dimension)) (EuclideanSpace ℝ (Fin R.dimension)))

end Ueda.Background
