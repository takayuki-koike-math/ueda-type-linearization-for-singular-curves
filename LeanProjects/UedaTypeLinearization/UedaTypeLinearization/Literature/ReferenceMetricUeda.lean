module
public import UedaTypeLinearization.Background.FlatLieGeometry

/-! The approved smooth Ueda input, stated for one reference Euclidean
metric per fixed finite coordinate-disc cover. Source: Hashimoto--Koike--
Matsumura, arXiv:2409.05300v1, Theorem 1.2; compare Hashimoto--Koike,
arXiv:2212.01360v2, Corollary 1.3 and Section 2.2.

Only the smooth analytic estimate remains external. Its change of metric
is proved here using the previously registered Lie geometry. The HKM
general L2 theorem is not used to deduce its own Ueda input. -/

@[expose] public section
open Set
open scoped Topology Manifold ContDiff
namespace Ueda.Literature
noncomputable section
open Ueda
set_option backward.isDefEq.respectTransparency false

variable {Z J : Type} [TopologicalSpace Z] {V : J → Set Z}

def metricDistance (Q : Flat.EuclideanClassMetric V) (x : Flat.Class V) : ℝ :=
  letI := Q.metric
  dist 1 x

theorem sameClass_distance_lower (hLie : Background.FlatHomExponential)
    (Q R : Flat.EuclideanClassMetric V) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * metricDistance Q x ≤ metricDistance R x := by
  have hc : @Continuous (Flat.Class V) (Flat.Class V)
      Q.metric.toUniformSpace.toTopologicalSpace
      R.metric.toUniformSpace.toTopologicalSpace (MonoidHom.id (Flat.Class V)) := by
    have he : Q.metric.toUniformSpace.toTopologicalSpace =
        R.metric.toUniformSpace.toTopologicalSpace :=
      Q.natural_topology.trans R.natural_topology.symm
    exact (congrArg (fun top => @Continuous (Flat.Class V) (Flat.Class V)
      Q.metric.toUniformSpace.toTopologicalSpace top id) he).mp
      (@continuous_id (Flat.Class V) Q.metric.toUniformSpace.toTopologicalSpace)
  obtain ⟨D⟩ := hLie Z Z J J V V Q R (MonoidHom.id _) hc
  obtain ⟨c, _, hpos, _, hb, _⟩ :=
    @Geometry.ExponentialPullbackData.distance_comparison
      (Flat.Class V) (Flat.Class V) inferInstance Q.metric Q.compact inferInstance R.metric
      (EuclideanSpace ℝ (Fin Q.dimension)) (EuclideanSpace ℝ (Fin R.dimension))
      inferInstance inferInstance inferInstance inferInstance inferInstance
      (MonoidHom.id _) D hc Function.injective_id
  exact ⟨c, hpos, hb⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

def UniformForMetric {I : Type} (W : I → Set Y) (Q : Flat.EuclideanClassMetric W) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ t : Flat.Cocycle W, Flat.classOf _ t ≠ 1 →
    FunctionCechCoercive (E := ℂ) Set.univ W (t.toComplex _)
      (K / metricDistance Q (Flat.classOf _ t))

/-- Only the estimate for one reference metric is needed for each fixed
disc cover. This is a reformulation of the approved literature input,
not an assertion that the analytic theorem has been proved. -/
def ReferenceMetricUeda (Y : Type) [TopologicalSpace Y] [ChartedSpace ℂ Y] : Prop :=
  IsManifold 𝓘(ℂ) ∞ Y → T2Space Y → CompactSpace Y → ConnectedSpace Y →
  ∀ (I : Type) [Fintype I] (D : I → Geometry.HolomorphicDisc Y),
    (∀ y, ∃ j, y ∈ (D j).domain) →
      ∃ Q : Flat.EuclideanClassMetric (fun j => (D j).domain), UniformForMetric _ Q

theorem uniformForMetric_transfer (hLie : Background.FlatHomExponential)
    {I : Type} (W : I → Set Y) (Q R : Flat.EuclideanClassMetric W)
    (hQ : UniformForMetric W Q) : UniformForMetric W R := by
  obtain ⟨c, hc, hlower⟩ := sameClass_distance_lower hLie R Q
  obtain ⟨K, hK, hb⟩ := hQ
  refine ⟨K / c, div_pos hK hc, ?_⟩
  intro t ht a ha B hB hd j x hx
  have hdist : 0 < metricDistance R (Flat.classOf W t) := by
    let : MetricSpace (Flat.Class W) := R.metric
    exact dist_pos.mpr ht.symm
  have he : K / metricDistance Q (Flat.classOf W t) ≤
      (K / c) / metricDistance R (Flat.classOf W t) := by
    rw [div_div]
    exact div_le_div_of_nonneg_left hK.le (mul_pos hc hdist) (hlower _)
  exact (hb t ht a ha B hB hd j x hx).trans (mul_le_mul_of_nonneg_right he hB)

theorem smoothUniformUeda_of_reference (hLie : Background.FlatHomExponential)
    (h : ReferenceMetricUeda Y) : Background.SmoothUniformUeda Y := by
  intro hm ht hc hn I hi D hD Q
  obtain ⟨R, hR⟩ := h hm ht hc hn I D hD
  exact uniformForMetric_transfer hLie _ R Q hR

end
end Ueda.Literature
