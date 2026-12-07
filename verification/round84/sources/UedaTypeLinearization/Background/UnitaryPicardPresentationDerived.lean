module
public import UedaTypeLinearization.Background.PicardEuclideanTransport

/-! Full C18 from the unchanged triangulation and normalization inputs.
The actual unitary Picard subgroup is a closed subgroup of a finite
torus with its natural all-cover topology. Metrics can be constructed
from that torus, and every given ordinary Euclidean metric has the
original finite isometric presentation. -/
@[expose] public section
open Set Topology
open scoped Manifold ContDiff
namespace Ueda.Ordinary.TriangulatedPicard
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] {C : Set X}
  [LocallyPathConnectedSpace C] (T : Ueda.Topology.FiniteTriangulation C)
  (P : PicardTheory C)
  (hinj : Function.Injective (P.toUnitary (cover T).domain (cover T).isOpen (cover T).covers))

include T hinj in
theorem unitary_finiteTorus_embedding :
    letI := unitaryTopology P
    ∃ (m : ℕ) (f : P.UnitaryClass →* (Fin m → Circle)), IsClosedEmbedding f := by
  let B := cover T
  letI := Flat.classTopology (B.center C)
  letI := unitaryTopology P
  obtain ⟨m,f,hf⟩ := T.flatClass_finiteTorus_embedding (B.center C)
    B.center_isOpen B.center_covers
  exact ⟨m,f.comp (P.fullClassEquiv B (center_simplyConnected T) hinj).symm.toMonoidHom,
    hf.comp (P.fullClassHomeomorph B (center_simplyConnected T) hinj).symm.isClosedEmbedding⟩

def sourceMetric : Flat.EuclideanClassMetric ((cover T).center C) :=
  (T.euclideanFlatClassMetric ((cover T).center C)
    (cover T).center_isOpen (cover T).center_covers).some

def euclideanMetric : EuclideanPicardMetric P :=
  P.metricOfFullCover (cover T) (center_simplyConnected T) hinj (sourceMetric T)

def constructedFullCover : FullEuclideanCover P (euclideanMetric T P hinj) where
  cover := cover T
  sourceMetric := sourceMetric T
  onto := onto T P
  isometry := P.metricOfFullCover_isometry (cover T) (center_simplyConnected T) hinj (sourceMetric T)

include T hinj in
theorem euclideanMetric_exists : Nonempty (EuclideanPicardMetric P) :=
  ⟨euclideanMetric T P hinj⟩

end
end Ueda.Ordinary.TriangulatedPicard

namespace Ueda.Background
noncomputable section
variable (X : Type) [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

/-- The unchanged original C18, proved from A04 and C12. Every ordinary
Euclidean metric is preserved, with an exactly isometric finite cover. -/
theorem unitaryPicardEuclideanPresentation_of_lojasiewicz
    (hL : LojasiewiczCompactCurveTriangulation)
    (hN : CurveNormalizationOneDimensionalConsequences X) :
    UnitaryPicardEuclideanPresentation X := by
  intro C hC hcompact P hinj d
  obtain ⟨T⟩ := hL X C hC hcompact
  obtain ⟨N,hN⟩ := hN C hC
  letI := (N.toNormalizedCurve hN).locallyPathConnectedSpace
  let B := Ordinary.TriangulatedPicard.cover T
  exact ⟨P.fullCoverForMetric B (Ordinary.TriangulatedPicard.center_simplyConnected T)
    (hinj B.Index B.domain B.isOpen B.covers) d⟩

end
end Ueda.Background
