module
public import UedaTypeLinearization.Background.FlatClassCompactTopology
public import UedaTypeLinearization.Background.CurveNormalizationStatement

/-! The topological part of C13 already follows from the accepted
normalization theorem. Proper surjective normalization makes the curve
a quotient of a locally connected Riemann surface. This does not assert
the remaining finite-dimensional Lie charts or Euclidean distances. -/
@[expose] public section
open Set Topology
open scoped Manifold ContDiff
namespace Ueda.Geometry
noncomputable section
variable {X J : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] {C : Set X}

theorem NormalizedCurve.locallyConnectedSpace (N : NormalizedCurve C) : LocallyConnectedSpace C := by
  letI : LocallyConnectedSpace N.Source := ChartedSpace.locallyConnectedSpace ℂ N.Source
  exact (N.proper.isClosedMap.isQuotientMap N.proper.continuous N.surjective).isCoinducing.locallyConnectedSpace

theorem NormalizedCurve.flatClass_topology (N : NormalizedCurve C)
    (V : J → Set X) (hV : ∀ j, IsOpen (V j)) :
    let W := fun j => (Subtype.val : C → X) ⁻¹' V j
    letI := Flat.classTopology W
    CompactSpace (Flat.Class W) ∧ T2Space (Flat.Class W) ∧ IsTopologicalGroup (Flat.Class W) := by
  letI := N.locallyConnectedSpace
  exact ⟨Flat.class_compactSpace _ (fun j => (hV j).preimage continuous_subtype_val),
    Flat.class_t2Space _ (fun j => (hV j).preimage continuous_subtype_val),
    Flat.class_topologicalGroup _⟩

end
end Ueda.Geometry

namespace Ueda.Background
open scoped Manifold ContDiff
variable {X J : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem compactCurveFlatTopology_of_normalization
    (hN : CurveNormalizationOneDimensionalConsequences X)
    (C : Set X) (hC : Geometry.ReducedAnalyticCurve C)
    (V : J → Set X) (hV : ∀ j, IsOpen (V j)) :
    let W := fun j => (Subtype.val : C → X) ⁻¹' V j
    letI := Flat.classTopology W
    CompactSpace (Flat.Class W) ∧ T2Space (Flat.Class W) ∧ IsTopologicalGroup (Flat.Class W) := by
  obtain ⟨N, hn⟩ := hN C hC
  exact (N.toNormalizedCurve hn).flatClass_topology V hV

end Ueda.Background
