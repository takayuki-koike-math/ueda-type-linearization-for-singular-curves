module
public import UedaTypeLinearization.Background.CompactRiemannMetricFromTriangulation
public import UedaTypeLinearization.UedaEstimate.GlobalUedaEstimate

/-! The established analytic Ueda estimates with C14 discharged.
The remaining named inputs here are the unchanged A04, C04, and C15.
The original estimate statements are used without weakening their covers
or replacing their cochains by a bounded subclass. -/
@[expose] public section
open Set
open scoped Manifold ContDiff
namespace Ueda
noncomputable section
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ∞ Y] [T2Space Y]

theorem UedaEstimate.uniform_for_metric_of_triangulation [CompactSpace Y] [ConnectedSpace Y]
    (hL : Background.LojasiewiczCompactCurveTriangulation)
    (hA : Background.PlaneHolomorphicAnalytic)
    (hLie : Background.FlatHomExponential)
    {J : Type} (V : J → Set Y) (hV : ∀ j, IsOpen (V j))
    (hc : ∀ y, ∃ j, y ∈ V j) (Q : Flat.EuclideanClassMetric V) :
    Literature.UniformForMetric V Q :=
  UedaEstimate.uniform_for_metric
    (Background.compactRiemannFlatMetric_of_lojasiewicz Y hL hA) hLie V hV hc Q

theorem referenceMetricUeda_of_triangulation
    (hL : Background.LojasiewiczCompactCurveTriangulation)
    (hA : Background.PlaneHolomorphicAnalytic)
    (hLie : Background.FlatHomExponential) : Literature.ReferenceMetricUeda Y :=
  referenceMetricUeda_proved
    (Background.compactRiemannFlatMetric_of_lojasiewicz Y hL hA) hLie

theorem smoothUniformUeda_of_triangulation
    (hL : Background.LojasiewiczCompactCurveTriangulation)
    (hA : Background.PlaneHolomorphicAnalytic)
    (hLie : Background.FlatHomExponential) : Background.SmoothUniformUeda Y :=
  smoothUniformUeda_proved
    (Background.compactRiemannFlatMetric_of_lojasiewicz Y hL hA) hLie

end
end Ueda
