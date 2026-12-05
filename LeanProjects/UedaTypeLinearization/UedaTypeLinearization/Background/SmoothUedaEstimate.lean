module

public import UedaTypeLinearization.CoverConstruction.FlatCocyclePullback
public import UedaTypeLinearization.CoverConstruction.CompactDistanceComparison

/-! LIT-001, explicitly authorized by the user in Round27.
Ueda, J. Math. Kyoto Univ. 22 (1982/83), Lemma 4, p. 601;
checked formulation: Hashimoto--Koike--Matsumura, arXiv:2409.05300v1,
Theorem 1.2, PDF p. 2. https://arxiv.org/pdf/2409.05300
This is an explicit literature premise, never a new global axiom.
Its scope is a smooth compact connected surface, actual coordinate discs,
actual nontrivial flat cocycles, their natural group topology, and Euclidean
distance. Singular descent is proved separately. -/

@[expose] public section
open Set
open scoped Manifold ContDiff
namespace Ueda.Flat
noncomputable section
variable {Z J : Type} [TopologicalSpace Z] (V : J → Set Z)

/-- Pointwise topology on the unitary transition functions. -/
def cocycleTopology : TopologicalSpace (Cocycle V) :=
  TopologicalSpace.induced (fun t : Cocycle V => fun j k (x : ↥(V j ∩ V k)) => t.val j k x)
    inferInstance

/-- The actual quotient topology, not a topology chosen on an unrelated group. -/
def classTopology : TopologicalSpace (Class V) :=
  TopologicalSpace.coinduced (classOf V) (cocycleTopology V)

theorem Refinement.continuous_pullClass {Y L : Type} [TopologicalSpace Y]
    (W : L → Set Y) (P : Refinement V W) :
    @Continuous (Class V) (Class W) (classTopology V) (classTopology W)
      (P.pullClass V W) := by
  letI : TopologicalSpace (Cocycle V) := cocycleTopology V
  letI : TopologicalSpace (Cocycle W) := cocycleTopology W
  have hval : Continuous (fun t : Cocycle V => fun j k (x : ↥(V j ∩ V k)) => t.val j k x) :=
    continuous_induced_dom
  have hp : Continuous (P.pull V W) := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro l
    apply continuous_pi
    intro m
    apply continuous_pi
    intro x
    exact (continuous_apply (⟨P.map x.val, P.subordinate l x.val x.property.1,
        P.subordinate m x.val x.property.2⟩ : ↥(V (P.index l) ∩ V (P.index m)))).comp
      ((continuous_apply (P.index m)).comp
        ((continuous_apply (P.index l)).comp hval))
  apply continuous_coinduced_dom.mpr
  exact continuous_coinduced_rng.comp hp

/-- Euclidean geometry on the actual flat class group. Local additivity
excludes distorted metrics such as a square root of a Euclidean distance.
Existence of this geometric model is not asserted by its definition. -/
structure EuclideanClassMetric where
  [metric : MetricSpace (Class V)]
  natural_topology : (inferInstance : TopologicalSpace (Class V)) = classTopology V
  [compact : CompactSpace (Class V)]
  [topologicalGroup : IsTopologicalGroup (Class V)]
  invariant : ∀ a b c : Class V, dist (a * c) (b * c) = dist a b
  dimension : ℕ
  chart : OpenPartialHomeomorph (Class V) (EuclideanSpace ℝ (Fin dimension))
  identity_mem : 1 ∈ chart.source
  chart_identity : chart 1 = 0
  local_add : ∀ a b, a ∈ chart.source → b ∈ chart.source → a * b ∈ chart.source →
    chart (a * b) = chart a + chart b
  local_distance : ∀ a b, a ∈ chart.source → b ∈ chart.source →
    dist a b = ‖chart a - chart b‖

end
end Ueda.Flat

namespace Ueda.Background
open Geometry Flat
variable (Y : Type) [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ∞ Y] [T2Space Y]

/-- The approved specialized smooth theorem. The bound is uniform in the
bundle, while the constant may depend on the fixed cover and metric. -/
def SmoothUniformUeda : Prop :=
  IsManifold 𝓘(ℂ) ∞ Y → T2Space Y →
  CompactSpace Y → ConnectedSpace Y →
  ∀ (J : Type) [Fintype J] (D : J → HolomorphicDisc Y), (∀ y, ∃ j, y ∈ (D j).domain) →
    ∀ Q : EuclideanClassMetric (fun j => (D j).domain),
      letI := Q.metric
      ∃ KY : ℝ, 0 < KY ∧ ∀ t : Cocycle (fun j => (D j).domain),
        classOf _ t ≠ 1 →
        FunctionCechCoercive (E := ℂ) Set.univ (fun j => (D j).domain)
          (t.toComplex _) (KY / dist 1 (classOf _ t))

end Ueda.Background
