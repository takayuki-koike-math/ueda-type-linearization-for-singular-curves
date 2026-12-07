module
public import UedaTypeLinearization.Normalization.CurvePathTopology
public import UedaTypeLinearization.Background.CompactCurveMetricFromTriangulation
public import UedaTypeLinearization.Background.UnitaryPicardPresentationDerived

/-! The old C13 and C18 consequences now use triangulation alone. The local
curve topology needed by their monodromy arguments no longer comes from C12. -/
@[expose] public section
open Set Topology
open scoped Manifold ContDiff
namespace Ueda.Background
noncomputable section
variable (X : Type) [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem compactCurveFlatMetric_of_triangulation
    (hL : LojasiewiczCompactCurveTriangulation) : CompactCurveFlatMetric X := by
  intro C hC hcompact J _ V hV hc
  obtain ⟨T⟩ := hL X C hC hcompact
  letI := Normalization.reducedCurve_locallyPathConnectedSpace C hC
  apply T.euclideanFlatClassMetric (fun j => (Subtype.val : C → X) ⁻¹' V j)
    (fun j => (hV j).preimage continuous_subtypeVal)
  intro x
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hc x.property)
  exact ⟨j, hj⟩

theorem unitaryPicardEuclideanPresentation_of_triangulation
    (hL : LojasiewiczCompactCurveTriangulation) : UnitaryPicardEuclideanPresentation X := by
  intro C hC hcompact P hinj d
  obtain ⟨T⟩ := hL X C hC hcompact
  letI := Normalization.reducedCurve_locallyPathConnectedSpace C hC
  let B := Ordinary.TriangulatedPicard.cover T
  exact ⟨P.fullCoverForMetric B (Ordinary.TriangulatedPicard.center_simplyConnected T)
    (hinj B.Index B.domain B.isOpen B.covers) d⟩

end
end Ueda.Background
