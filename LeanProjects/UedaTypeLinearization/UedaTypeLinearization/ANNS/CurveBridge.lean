module
public import UedaTypeLinearization.ANNS.TriangulationBridge
public import UedaTypeLinearization.Normalization.ProvedNormalization
public import UedaTypeLinearization.Normalization.CurveMetricConsequences

@[expose] public section

/-! Conditional reductions only. No existence theorem for triangulations is assumed globally. -/
open Set
open scoped Topology Manifold ContDiff

namespace Ueda.Background
noncomputable section

/-- Proved in UedaRiemann from the compact Riemann surface theorem in ANNS. Connectedness is not required. -/
def CompactRiemannTriangulable : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ∞ Y] [T2Space Y] [CompactSpace Y],
      ANNS.SimplicialStars.Triangulable Y

theorem riemannMetric_of_anns (h : CompactRiemannTriangulable)
    (Y : Type) [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ∞ Y] [T2Space Y] : CompactRiemannFlatMetric Y := by
  intro hcompact J _ D hc
  let : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace ℂ Y
  let := hcompact
  obtain ⟨T⟩ := Ueda.Topology.finiteTriangulation_of_triangulable (h Y)
  exact T.euclideanFlatClassMetric (fun j => (D j).domain) (fun j => (D j).isOpen) hc

/-- Conditional conversion for all compact reduced curves. Its hypothesis is stronger
than the Riemann surface result. Neither manuscript theorem uses this conversion. -/
theorem fullA04_of_anns
    (h : ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
      [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] (C : Set X),
        Geometry.ReducedAnalyticCurve C → IsCompact C → ANNS.SimplicialStars.Triangulable C) :
    LojasiewiczCompactCurveTriangulation := by
  intro X _ _ _ _ C hC hc
  let : CompactSpace C := isCompact_iff_compactSpace.mp hc
  exact Ueda.Topology.finiteTriangulation_of_triangulable (h X C hC hc)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem curveTriangulation_of_anns (h : CompactRiemannTriangulable)
    (C : Set X) (hC : Geometry.ReducedAnalyticCurve C) (hc : IsCompact C)
    (hl : Geometry.CurveLocallyIrreducible C) :
    Nonempty (Ueda.Topology.FiniteTriangulation C) := by
  let N := Normalization.normalizedCurve C hC
  let := N.compactSpace hc
  obtain ⟨T⟩ := Ueda.Topology.finiteTriangulation_of_triangulable (h N.Source)
  exact ⟨⟨T.vertices, T.complex, (N.homeomorph hc hl).symm.trans T.equiv⟩⟩

def CurveFlatMetricAt (C : Set X) : Prop :=
  ∀ (J : Type) [Fintype J] (V : J → Set X), (∀ j, IsOpen (V j)) → (C ⊆ ⋃ j, V j) →
    Nonempty (Flat.EuclideanClassMetric (fun j => (Subtype.val : C → X) ⁻¹' V j))

def UnitaryPresentationAt (C : Set X) : Prop :=
  ∀ P : Ordinary.PicardTheory C,
    (∀ (R : Type) (V : R → Set X) (hV : ∀ a, IsOpen (V a)) (hc : C ⊆ ⋃ a, V a),
      Function.Injective (P.toUnitary V hV hc)) →
    ∀ d : Ordinary.EuclideanPicardMetric P, Nonempty (Ordinary.FullEuclideanCover P d)

theorem curveMetric_of_anns (h : CompactRiemannTriangulable)
    (C : Set X) (hC : Geometry.ReducedAnalyticCurve C) (hc : IsCompact C)
    (hl : Geometry.CurveLocallyIrreducible C) : CurveFlatMetricAt C := by
  intro J _ V hV hcover
  obtain ⟨T⟩ := curveTriangulation_of_anns h C hC hc hl
  let := Normalization.reducedCurve_locallyPathConnectedSpace C hC
  apply T.euclideanFlatClassMetric (fun j => (Subtype.val : C → X) ⁻¹' V j)
    (fun j => (hV j).preimage continuous_subtypeVal)
  intro x
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover x.property)
  exact ⟨j, hj⟩

theorem unitaryPresentation_of_anns (h : CompactRiemannTriangulable)
    (C : Set X) (hC : Geometry.ReducedAnalyticCurve C) (hc : IsCompact C)
    (hl : Geometry.CurveLocallyIrreducible C) : UnitaryPresentationAt C := by
  intro P hinj d
  obtain ⟨T⟩ := curveTriangulation_of_anns h C hC hc hl
  let := Normalization.reducedCurve_locallyPathConnectedSpace C hC
  let B := Ordinary.TriangulatedPicard.cover T
  exact ⟨P.fullCoverForMetric B (Ordinary.TriangulatedPicard.center_simplyConnected T)
    (hinj B.Index B.domain B.isOpen B.covers) d⟩

end
end Ueda.Background
