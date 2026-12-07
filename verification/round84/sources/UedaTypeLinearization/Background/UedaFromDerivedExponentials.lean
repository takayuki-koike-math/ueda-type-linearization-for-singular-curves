module
public import UedaTypeLinearization.Background.CompactRiemannMetricFromTriangulation
public import UedaTypeLinearization.Background.FlatHomExponentialDerived
public import UedaTypeLinearization.Background.UedaFromRiemannTriangulation

/-! The established Ueda estimates with both C14 and C15 discharged.
The remaining named inputs are the unchanged A04 and C04. The full original
estimate statements and covers are retained. -/
@[expose] public section
open Set
open scoped Manifold ContDiff
namespace Ueda
noncomputable section
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ∞ Y] [T2Space Y]

theorem UedaEstimate.uniform_for_metric_of_classical_geometry [CompactSpace Y] [ConnectedSpace Y]
    (hL : Background.LojasiewiczCompactCurveTriangulation)
    (hA : Background.PlaneHolomorphicAnalytic)
    {J : Type} (V : J → Set Y) (hV : ∀ j, IsOpen (V j))
    (hc : ∀ y, ∃ j, y ∈ V j) (Q : Flat.EuclideanClassMetric V) :
    Literature.UniformForMetric V Q :=
  UedaEstimate.uniform_for_metric
    (Background.compactRiemannFlatMetric_of_lojasiewicz Y hL hA)
    Background.flatHomExponential_proved V hV hc Q

theorem referenceMetricUeda_of_classical_geometry
    (hL : Background.LojasiewiczCompactCurveTriangulation)
    (hA : Background.PlaneHolomorphicAnalytic) : Literature.ReferenceMetricUeda Y :=
  referenceMetricUeda_proved
    (Background.compactRiemannFlatMetric_of_lojasiewicz Y hL hA) Background.flatHomExponential_proved

theorem smoothUniformUeda_of_classical_geometry
    (hL : Background.LojasiewiczCompactCurveTriangulation)
    (hA : Background.PlaneHolomorphicAnalytic) : Background.SmoothUniformUeda Y :=
  smoothUniformUeda_proved
    (Background.compactRiemannFlatMetric_of_lojasiewicz Y hL hA) Background.flatHomExponential_proved

end
end Ueda
