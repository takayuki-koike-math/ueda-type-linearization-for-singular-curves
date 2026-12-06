module
public import UedaTypeLinearization.Background.LocalGroupExponentials

/-! Continuous homomorphisms become real-linear in additive local charts.
The linear map and global exponential naturality are constructed here. -/
@[expose] public section
open Set Filter Metric
open scoped Topology
namespace Ueda.LocalExponential.AdditiveChart
noncomputable section
variable {H H' : Type*} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CommGroup H'] [TopologicalSpace H'] [IsTopologicalGroup H']
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (C : AdditiveChart H E) (D : AdditiveChart H' F) (f : H →* H')

def representative (v : E) : F := D.chart (f (C.chart.symm v))

@[simp] theorem representative_zero : C.representative D f 0 = 0 := by
  simp only [representative, C.inverse_zero, map_one, D.chart_identity]

theorem representative_continuousAt_zero (hf : Continuous f) :
    ContinuousAt (C.representative D f) 0 := by
  apply ContinuousAt.comp (g := D.chart)
  · simpa only [C.inverse_zero, map_one] using D.chart.continuousAt D.identity_mem
  · exact hf.continuousAt.comp C.inverse_continuousAt_zero

theorem exists_representative_ball (hf : Continuous f) : ∃ r : ℝ, 0 < r ∧
    (∀ v, ‖v‖ < r → f (C.chart.symm v) ∈ D.chart.source) ∧
    ∀ x y, ‖x‖ < r → ‖y‖ < r → ‖x+y‖ < r →
      C.representative D f (x+y) = C.representative D f x + C.representative D f y := by
  have hc : ContinuousAt (fun v => f (C.chart.symm v)) (0 : E) :=
    hf.continuousAt.comp C.inverse_continuousAt_zero
  have hp : (fun v => f (C.chart.symm v)) ⁻¹' D.chart.source ∈ 𝓝 (0 : E) :=
    hc.preimage_mem_nhds (by simpa only [C.inverse_zero, map_one] using
      D.chart.open_source.mem_nhds D.identity_mem)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds (0 : E) C.radius_pos) hp)
  have hs : ∀ v, ‖v‖ < r → ‖v‖ < C.radius ∧ f (C.chart.symm v) ∈ D.chart.source := by
    intro v hv
    have h := hsub (show v ∈ ball (0 : E) r by simpa using hv)
    exact ⟨by simpa using h.1,h.2⟩
  refine ⟨r,hr,fun v hv => (hs v hv).2,?_⟩
  intro x y hx hy hxy
  have he := C.inverse_add (hs x hx).1 (hs y hy).1 (hs (x+y) hxy).1
  have ht : f (C.chart.symm x) * f (C.chart.symm y) ∈ D.chart.source := by
    simpa only [he, map_mul] using (hs (x+y) hxy).2
  simp only [representative, he, map_mul]
  exact D.local_add _ _ (hs x hx).2 (hs y hy).2 ht

def localRadius (hf : Continuous f) : ℝ := Classical.choose (C.exists_representative_ball D f hf)
theorem localRadius_pos (hf : Continuous f) : 0 < C.localRadius D f hf :=
  (Classical.choose_spec (C.exists_representative_ball D f hf)).1
theorem image_mem_source (hf : Continuous f) (v : E) (hv : ‖v‖ < C.localRadius D f hf) :
    f (C.chart.symm v) ∈ D.chart.source :=
  (Classical.choose_spec (C.exists_representative_ball D f hf)).2.1 v hv

def representativeBall (hf : Continuous f) : LocalAdditive.BallAddMap E F where
  toFun := C.representative D f
  radius := C.localRadius D f hf
  radius_pos := C.localRadius_pos D f hf
  map_zero' := C.representative_zero D f
  map_add' := (Classical.choose_spec (C.exists_representative_ball D f hf)).2.2

def linear (hf : Continuous f) : E →L[ℝ] F :=
  (C.representativeBall D f hf).extensionHom.toRealLinearMap
    ((C.representativeBall D f hf).extension_continuous (C.representative_continuousAt_zero D f hf))

theorem linear_eq (hf : Continuous f) (v : E) (hv : ‖v‖ < C.localRadius D f hf) :
    C.linear D f hf v = D.chart (f (C.chart.symm v)) :=
  (C.representativeBall D f hf).extensionHom_eq v hv

theorem naturality (hf : Continuous f) (v : E) :
    f (C.exp v) = D.exp (C.linear D f hf v) := by
  let T := C.linear D f hf
  have hp : T ⁻¹' ball (0 : F) D.radius ∈ 𝓝 (0 : E) :=
    T.continuous.continuousAt.preimage_mem_nhds (by simpa using ball_mem_nhds (0 : F) D.radius_pos)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds (0 : E) (lt_min C.radius_pos (C.localRadius_pos D f hf))) hp)
  have he : f.toAdditive.comp C.expHom = D.expHom.comp T.toLinearMap.toAddMonoidHom := by
    apply LocalAdditive.hom_eq_of_local_eq _ _ r hr
    intro x hx
    have hs := hsub (show x ∈ ball (0 : E) r by simpa using hx)
    have hleft : ‖x‖ < min C.radius (C.localRadius D f hf) := by simpa using hs.1
    have hright : ‖T x‖ < D.radius := by simpa using hs.2
    change f (C.exp x) = D.exp (T x)
    rw [C.exp_eq_inverse x (lt_min_iff.mp hleft).1, D.exp_eq_inverse _ hright,
      C.linear_eq D f hf x (lt_min_iff.mp hleft).2,
      D.chart.left_inv (C.image_mem_source D f hf x (lt_min_iff.mp hleft).2)]
  exact congrArg (fun a : E →+ Additive H' => (a v).toMul) he

end
end Ueda.LocalExponential.AdditiveChart
