module
public import UedaTypeLinearization.Background.TriangulatedFlatClassEmbedding
public import UedaTypeLinearization.Background.FiniteTorusClassMetric
public import UedaTypeLinearization.Background.FlatLieGeometry

/-! C13 is a theorem from ordinary finite triangulation and the already
accepted normalization theorem. Neither H1, monodromy, compact group
structure nor Euclidean metric data occur in the triangulation input. -/
@[expose] public section
open Set Topology
open scoped Manifold ContDiff
namespace Ueda.Topology
noncomputable section
variable {Z J : Type} [TopologicalSpace Z] [LocallyPathConnectedSpace Z]
  (T : FiniteTriangulation Z) (V : J → Set Z)

include T in
theorem FiniteTriangulation.euclideanFlatClassMetric
    (hV : ∀ j, IsOpen (V j)) (hc : ∀ x, ∃ j, x ∈ V j) :
    Nonempty (Flat.EuclideanClassMetric V) := by
  obtain ⟨m,f,hf⟩ := T.flatClass_finiteTorus_embedding V hV hc
  exact ⟨Flat.euclideanClassMetricOfCircleEmbedding V hV f hf⟩
end
end Ueda.Topology

namespace Ueda.Background
noncomputable section
variable (X : Type) [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem compactCurveFlatMetric_of_lojasiewicz
    (hL : LojasiewiczCompactCurveTriangulation)
    (hN : CurveNormalizationOneDimensionalConsequences X) : CompactCurveFlatMetric X := by
  intro C hC hcompact J _ V hV hc
  obtain ⟨T⟩ := hL X C hC hcompact
  obtain ⟨N,hN⟩ := hN C hC
  letI := (N.toNormalizedCurve hN).locallyPathConnectedSpace
  apply T.euclideanFlatClassMetric (fun j => (Subtype.val : C → X) ⁻¹' V j)
    (fun j => (hV j).preimage continuous_subtypeVal)
  intro x
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hc x.property)
  exact ⟨j,hj⟩

end
end Ueda.Background
