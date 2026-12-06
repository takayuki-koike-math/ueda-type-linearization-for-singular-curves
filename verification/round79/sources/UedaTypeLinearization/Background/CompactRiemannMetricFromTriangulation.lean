module
public import UedaTypeLinearization.Background.RiemannProductZeroSection
public import UedaTypeLinearization.Background.CompactCurveMetricFromTriangulation

/-! Compact Riemann surfaces inherit finite triangulations by applying
the unchanged A04 to the actual zero section in Y × C. The existing C04
is used only in verifying the zero section's local ring. All metric and
cover constructions are the proved Round73 constructions. -/
@[expose] public section
open Set Topology
open scoped Manifold ContDiff
namespace Ueda.Riemann
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (Y : Type) [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ∞ Y] [T2Space Y]

theorem compact_finitelyTriangulated [CompactSpace Y]
    (hL : Background.LojasiewiczCompactCurveTriangulation)
    (hA : Background.PlaneHolomorphicAnalytic) :
    Nonempty (Ueda.Topology.FiniteTriangulation Y) := by
  letI : ChartedSpace (ℂ × ℂ) (Y × ℂ) := prodChartedSpace ℂ Y ℂ ℂ
  letI : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ (Y × ℂ) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod Y ℂ
  obtain ⟨T⟩ := hL (Y × ℂ) (zeroSection Y)
    (zeroSection_reducedAnalyticCurve Y hA) (zeroSection_isCompact Y)
  exact ⟨{
    vertices := T.vertices
    complex := T.complex
    equiv := (zeroSectionHomeomorph Y).trans T.equiv }⟩

theorem compact_openCoverMetric [CompactSpace Y]
    (hL : Background.LojasiewiczCompactCurveTriangulation)
    (hA : Background.PlaneHolomorphicAnalytic)
    {J : Type} (V : J → Set Y) (hV : ∀ j, IsOpen (V j))
    (hc : ∀ y, ∃ j, y ∈ V j) : Nonempty (Flat.EuclideanClassMetric V) := by
  letI : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace ℂ Y
  obtain ⟨T⟩ := compact_finitelyTriangulated Y hL hA
  exact T.euclideanFlatClassMetric V hV hc

end
end Ueda.Riemann

namespace Ueda.Background
noncomputable section
open Geometry
variable (Y : Type) [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ∞ Y] [T2Space Y]

/-- The complete original C14, without a new geometric or metric premise. -/
theorem compactRiemannFlatMetric_of_lojasiewicz
    (hL : LojasiewiczCompactCurveTriangulation)
    (hA : PlaneHolomorphicAnalytic) : CompactRiemannFlatMetric Y := by
  intro hcompact J _ D hc
  letI := hcompact
  exact Riemann.compact_openCoverMetric Y hL hA
    (fun j => (D j).domain) (fun j => (D j).isOpen) hc

end
end Ueda.Background
