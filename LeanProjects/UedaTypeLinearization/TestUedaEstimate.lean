module
public import UedaTypeLinearization.ManuscriptUedaAssembly

open Set
open scoped Manifold ContDiff

-- Regression: the analytic theorem is obtainable from exactly the two
-- pre-existing qualitative geometric inputs, with no literature premise.
example {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ∞ Y] [T2Space Y]
    (hMetric : Ueda.Background.CompactRiemannFlatMetric Y)
    (hLie : Ueda.Background.FlatHomExponential) : Ueda.Background.SmoothUniformUeda Y :=
  Ueda.smoothUniformUeda_proved hMetric hLie

-- Regression: after constructing a finite shrinking, the resulting estimate
-- concerns every original open-set cochain. No quarter-disc or boundedness
-- condition is present in this endpoint's inputs.
example {Y J : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ∞ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    (hMetric : Ueda.Background.CompactRiemannFlatMetric Y)
    (hLie : Ueda.Background.FlatHomExponential)
    (V : J → Set Y) (hV : ∀ j, IsOpen (V j)) (hcover : ∀ y, ∃ j, y ∈ V j)
    (Q : Ueda.Flat.EuclideanClassMetric V) : Ueda.Literature.UniformForMetric V Q :=
  Ueda.UedaEstimate.uniform_for_metric hMetric hLie V hV hcover Q

-- The zero transition-error case is included; no division by this error.
example {Z J : Type} [TopologicalSpace Z] (V : J → Set Z)
    (t : Ueda.Flat.Cocycle V) (h : Ueda.Flat.TransitionSmall V t 0) : t = 1 :=
  Ueda.Flat.transitionSmall_zero V h

#check Ueda.Manuscript.theorem_1_1_intrinsic
#check Ueda.Manuscript.theorem_1_2_classical
#check Ueda.Manuscript.theorem_1_2_classical_arbitrary
#print axioms Ueda.UedaEstimate.uniform_for_metric
#print axioms Ueda.referenceMetricUeda_proved
#print axioms Ueda.Manuscript.theorem_1_2_classical
#print axioms Ueda.Manuscript.theorem_1_2_classical_arbitrary
