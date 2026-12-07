module
public import UedaTypeLinearization.Background.LocalHomLinearization

/-! The complete original C15 follows from the existing Euclidean chart
fields. No classical background premise, Lie theorem, or estimate is added. -/
@[expose] public section
open Set Filter Metric
open scoped Topology
namespace Ueda.Flat
noncomputable section
variable {Z J : Type} [TopologicalSpace Z] {V : J → Set Z}

def EuclideanClassMetric.additiveChart (Q : EuclideanClassMetric V) :
    letI := Q.metric
    LocalExponential.AdditiveChart (Class V) (EuclideanSpace ℝ (Fin Q.dimension)) := by
  letI := Q.metric
  exact {
    chart := Q.chart
    identity_mem := Q.identity_mem
    chart_identity := Q.chart_identity
    local_add := Q.local_add }

end
end Ueda.Flat

namespace Ueda.Background
noncomputable section
open Flat Geometry LocalExponential
set_option backward.isDefEq.respectTransparency false

/-- Full C15, proved without any named background input. The global
exponentials are continuous homomorphisms, constructed in the preceding
modules by extending the actual inverse charts. -/
theorem flatHomExponential_proved : FlatHomExponential := by
  intro Z Y J K _ _ V W Q R
  letI := Q.metric
  letI := R.metric
  letI := Q.topologicalGroup
  letI := R.topologicalGroup
  intro f hf
  let C := Q.additiveChart
  let D := R.additiveChart
  let T := C.linear D f hf
  let r := C.localRadius D f hf
  let U : Set (Class V) := C.chart.source ∩ C.chart ⁻¹' ball 0 r
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact inter_mem (C.chart.open_source.mem_nhds hx.1)
      ((C.chart.continuousAt hx.1).preimage_mem_nhds (isOpen_ball.mem_nhds hx.2))
  have h1 : (1 : Class V) ∈ U := by
    refine ⟨C.identity_mem,?_⟩
    simpa only [mem_preimage, C.chart_identity, mem_ball, dist_self] using C.localRadius_pos D f hf
  refine ⟨{
    expSource := C.exp
    expTarget := D.exp
    linear := T.toLinearMap
    natural := C.naturality D f hf
    radius := C.radius
    radius_pos := C.radius_pos
    exp_injective := C.exp_injective
    domain := U
    isOpen := hU
    identity_mem := h1
    coord := C.chart
    source_norm := ?_
    target_norm := ?_ }⟩
  · intro x hx
    change dist 1 x = ‖Q.chart x‖
    have he := Q.local_distance 1 x Q.identity_mem hx.1
    simpa only [Q.chart_identity, zero_sub, norm_neg] using he
  · intro x hx
    have hv : ‖C.chart x‖ < C.localRadius D f hf := by simpa using hx.2
    have hi : f x ∈ D.chart.source := by
      simpa only [C.chart.left_inv hx.1] using C.image_mem_source D f hf (C.chart x) hv
    have ht : T (C.chart x) = D.chart (f x) := by
      simpa only [C.chart.left_inv hx.1] using C.linear_eq D f hf (C.chart x) hv
    change dist 1 (f x) = ‖T (C.chart x)‖
    rw [ht]
    change dist 1 (f x) = ‖R.chart (f x)‖
    have he := R.local_distance 1 (f x) R.identity_mem hi
    simpa only [R.chart_identity, zero_sub, norm_neg] using he

end
end Ueda.Background
