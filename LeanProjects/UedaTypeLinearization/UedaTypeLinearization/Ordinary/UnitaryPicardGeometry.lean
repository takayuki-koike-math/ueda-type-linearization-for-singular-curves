module

public import UedaTypeLinearization.OrdinaryTorsionPicardAssembly

/-! Ordinary P(C) with its natural all-cover topology and Euclidean metric.
BG-018 is the classical finite full-cover/character presentation theorem.
It transports a Euclidean metric along the classifying group isomorphism;
it contains no Diophantine bound, analytic estimate or PreparedCover. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Ordinary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option Elab.async false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] (C : Set X)

structure FlatOpenCover where
  Index : Type
  domain : Index → Set X
  isOpen : ∀ a, IsOpen (domain a)
  covers : C ⊆ ⋃ a, domain a

abbrev FlatOpenCover.center (A : FlatOpenCover C) (a : A.Index) : Set C :=
  (Subtype.val : C → X) ⁻¹' A.domain a

abbrev AllFlatPresentations := Σ A : FlatOpenCover C, Flat.Class (A.center C)

def allFlatTopology : TopologicalSpace (AllFlatPresentations C) := by
  letI (A : FlatOpenCover C) : TopologicalSpace (Flat.Class (A.center C)) :=
    Flat.classTopology (A.center C)
  infer_instance

variable {C} (P : PicardTheory C)

def allFlatToUnitary (q : AllFlatPresentations C) : P.UnitaryClass :=
  P.toUnitary q.1.domain q.1.isOpen q.1.covers q.2

/-- Final topology from all LC unitary Cech presentations. Thus no topology
on the full holomorphic Picard group is silently substituted for P(C). -/
def unitaryTopology : TopologicalSpace P.UnitaryClass :=
  TopologicalSpace.coinduced (allFlatToUnitary P) (allFlatTopology C)

/-- The usual translation-invariant, locally Euclidean metric on P(C),
with the natural unitary-character topology. -/
structure EuclideanPicardMetric where
  [metric : MetricSpace P.UnitaryClass]
  natural_topology : (inferInstance : TopologicalSpace P.UnitaryClass) = unitaryTopology P
  [compact : CompactSpace P.UnitaryClass]
  [topologicalGroup : IsTopologicalGroup P.UnitaryClass]
  invariant : ∀ a b c : P.UnitaryClass, dist (a * c) (b * c) = dist a b
  dimension : ℕ
  chart : OpenPartialHomeomorph P.UnitaryClass (EuclideanSpace ℝ (Fin dimension))
  identity_mem : 1 ∈ chart.source
  chart_identity : chart 1 = 0
  local_add : ∀ a b, a ∈ chart.source → b ∈ chart.source → a * b ∈ chart.source →
    chart (a * b) = chart a + chart b
  local_distance : ∀ a b, a ∈ chart.source → b ∈ chart.source →
    dist a b = ‖chart a - chart b‖

structure FullEuclideanCover (d : EuclideanPicardMetric P) where
  cover : FlatOpenCover C
  [finite : Fintype cover.Index]
  sourceMetric : Flat.EuclideanClassMetric (cover.center C)
  onto : Function.Surjective (P.toUnitary cover.domain cover.isOpen cover.covers)
  isometry : letI := sourceMetric.metric; letI := d.metric
    Isometry (P.toUnitary cover.domain cover.isOpen cover.covers)

end
end Ueda.Ordinary

namespace Ueda.Background
open Set
open scoped Topology Manifold ContDiff
variable (X : Type) [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

/-- BG-018. On a compact locally contractible complex curve, sufficiently
small finitely many open sets trivialize every rank-one unitary local system.
The Cech quotient has the character-group topology; transporting any ordinary
Euclidean metric to this full presentation is Euclidean and isometric.

Sources: ANNS II.3.81 (constant-sheaf comparison), III.2.55 (local
triangulation), III.2.123, and the character/metric discussion on p.549.
The finite-cover argument is topological and also applies to singular curves.
Injectivity into the holomorphic Picard group is an explicit prerequisite,
proved from compact reduced norm rigidity before this background is used. -/
def UnitaryPicardEuclideanPresentation : Prop :=
  ∀ (C : Set X), Geometry.ReducedAnalyticCurve C → IsCompact C →
    ∀ P : Ordinary.PicardTheory C,
      (∀ (R : Type) (V : R → Set X) (hV : ∀ a, IsOpen (V a)) (hc : C ⊆ ⋃ a, V a),
        Function.Injective (P.toUnitary V hV hc)) →
      ∀ d : Ordinary.EuclideanPicardMetric P, Nonempty (Ordinary.FullEuclideanCover P d)

end Ueda.Background
