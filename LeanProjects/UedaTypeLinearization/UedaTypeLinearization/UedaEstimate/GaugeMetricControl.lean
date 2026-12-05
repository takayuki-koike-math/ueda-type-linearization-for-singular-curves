module
public import UedaTypeLinearization.UedaEstimate.CocycleMetricControl

@[expose] public section
open Set
namespace Ueda.Flat
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {Z J : Type} [TopologicalSpace Z] (V : J → Set Z)

/-- The same class has small transitions after a constant unitary gauge.
The transition on each overlap may be any locally constant function. -/
theorem gauge_transition_distance_bound (Q : EuclideanClassMetric V) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : Cocycle V) (u : J → Circle) (b : ℝ), 0 ≤ b →
      (∀ j k (x : ↥(V j ∩ V k)), ‖(t.val j k x : ℂ) * (u k : ℂ) - (u j : ℂ)‖ ≤ b) →
      Literature.metricDistance Q (classOf V t) ≤ C * b := by
  obtain ⟨C, hC, hbound⟩ := transition_distance_bound V Q
  refine ⟨C, hC, ?_⟩
  intro t u b hb hu
  let v : Cochain V := fun j => LocallyConstant.const _ (u j)
  let s : Cocycle V := (coboundary V v)⁻¹ * t
  have hc : classOf V s = classOf V t := by
    have hv : classOf V (coboundary V v) = 1 :=
      (classOf_eq_one_iff V _).mpr ⟨v, rfl⟩
    simp only [s, map_mul, map_inv, hv, inv_one, one_mul]
  have hs : TransitionSmall V s b := by
    intro j k x
    change ‖(((u j / u k)⁻¹ * t.val j k x : Circle) : ℂ) - 1‖ ≤ b
    rw [Circle.coe_mul, Circle.coe_inv, Circle.coe_div]
    have he : ((u j : ℂ) / (u k : ℂ))⁻¹ * (t.val j k x : ℂ) - 1 =
        ((t.val j k x : ℂ) * (u k : ℂ) - (u j : ℂ)) / (u j : ℂ) := by
      field_simp [Circle.coe_ne_zero]
    rw [he, norm_div, Circle.norm_coe, div_one]
    exact hu j k x
  rw [← hc]
  exact hbound s b hb hs

/-- A refinement of the identity preserves flat classes injectively, and
the already registered Lie background gives the needed lower comparison. -/
theorem refinement_distance_lower (hLie : Background.FlatHomExponential)
    {L : Type} (W : L → Set Z) (P : Refinement V W)
    (he : ∀ z, P.map z = z) (hW : ∀ l, IsOpen (W l)) (hcover : ∀ z, ∃ l, z ∈ W l)
    (Q : EuclideanClassMetric V) (R : EuclideanClassMetric W) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * Literature.metricDistance Q x ≤
      Literature.metricDistance R (P.pullClass V W x) := by
  have hc : @Continuous (Class V) (Class W)
      Q.metric.toUniformSpace.toTopologicalSpace R.metric.toUniformSpace.toTopologicalSpace
      (P.pullClass V W) := by
    exact (congrArg₂ (fun s t => @Continuous (Class V) (Class W) s t (P.pullClass V W))
      Q.natural_topology R.natural_topology).mpr (P.continuous_pullClass V W)
  obtain ⟨D⟩ := hLie Z Z J L V W Q R (P.pullClass V W) hc
  obtain ⟨c, _, hcpos, _, hb, _⟩ :=
    @Geometry.ExponentialPullbackData.distance_comparison
      (Class V) (Class W) inferInstance Q.metric Q.compact inferInstance R.metric
      (EuclideanSpace ℝ (Fin Q.dimension)) (EuclideanSpace ℝ (Fin R.dimension))
      inferInstance inferInstance inferInstance inferInstance inferInstance
      (P.pullClass V W) D hc
      (P.pullClass_injective V W (Homeomorph.refl Z) he hW hcover)
  exact ⟨c, hcpos, hb⟩

end
end Ueda.Flat
