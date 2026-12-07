module
public import UedaTypeLinearization.Analyticity.PlaneAnalyticity
public import UedaTypeLinearization.Background.UedaFromDerivedExponentials

/-! All three Ueda estimate statements, with A04 as their sole named
background input. Neither analyticity nor any analytic estimate is assumed. -/
@[expose] public section
open Set
open scoped Manifold ContDiff
namespace Ueda
noncomputable section
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ∞ Y] [T2Space Y]

theorem UedaEstimate.uniform_for_metric_of_triangulation_only [CompactSpace Y] [ConnectedSpace Y]
    (hL : Background.LojasiewiczCompactCurveTriangulation)
    {J : Type} (V : J → Set Y) (hV : ∀ j, IsOpen (V j))
    (hc : ∀ y, ∃ j, y ∈ V j) (Q : Flat.EuclideanClassMetric V) :
    Literature.UniformForMetric V Q :=
  UedaEstimate.uniform_for_metric_of_classical_geometry hL
    Background.planeHolomorphicAnalytic_proved V hV hc Q

theorem referenceMetricUeda_of_triangulation_only
    (hL : Background.LojasiewiczCompactCurveTriangulation) : Literature.ReferenceMetricUeda Y :=
  referenceMetricUeda_of_classical_geometry hL Background.planeHolomorphicAnalytic_proved

theorem smoothUniformUeda_of_triangulation_only
    (hL : Background.LojasiewiczCompactCurveTriangulation) : Background.SmoothUniformUeda Y :=
  smoothUniformUeda_of_classical_geometry hL Background.planeHolomorphicAnalytic_proved

end
end Ueda

