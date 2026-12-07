module
public import UedaTypeLinearization.Background.LocallyAdditiveExtension

/-! Actual continuous exponential homomorphisms obtained by extending
locally additive inverse charts. No Lie exponential theorem is assumed. -/
@[expose] public section
open Set Filter Metric
open scoped Topology
namespace Ueda.LocalExponential
noncomputable section
variable {H : Type*} [CommGroup H] [TopologicalSpace H]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The additive part of an existing Euclidean group chart. -/
structure AdditiveChart (H E : Type*) [CommGroup H] [TopologicalSpace H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  chart : OpenPartialHomeomorph H E
  identity_mem : 1 ∈ chart.source
  chart_identity : chart 1 = 0
  local_add : ∀ a b, a ∈ chart.source → b ∈ chart.source → a*b ∈ chart.source →
    chart (a*b) = chart a + chart b

namespace AdditiveChart
variable (C : AdditiveChart H E)

theorem zero_mem_target : (0 : E) ∈ C.chart.target := by
  rw [← C.chart_identity]
  exact C.chart.map_source C.identity_mem

theorem inverse_zero : C.chart.symm 0 = 1 := by
  rw [← C.chart_identity, C.chart.left_inv C.identity_mem]

theorem inverse_continuousAt_zero : ContinuousAt C.chart.symm 0 :=
  C.chart.symm.continuousAt C.zero_mem_target

variable [IsTopologicalGroup H]

theorem exists_inverse_ball : ∃ r : ℝ, 0 < r ∧ ball (0 : E) r ⊆ C.chart.target ∧
    ∀ x y, ‖x‖ < r → ‖y‖ < r → ‖x+y‖ < r →
      C.chart.symm (x+y) = C.chart.symm x * C.chart.symm y := by
  obtain ⟨U,hU,hUU⟩ := exists_nhds_one_split (C.chart.open_source.mem_nhds C.identity_mem)
  have hp : C.chart.symm ⁻¹' U ∈ 𝓝 (0 : E) :=
    C.inverse_continuousAt_zero.preimage_mem_nhds (by simpa only [C.inverse_zero] using hU)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (C.chart.open_target.mem_nhds C.zero_mem_target) hp)
  refine ⟨r,hr,fun x hx => (hsub hx).1,?_⟩
  intro x y hx hy hxy
  have hxt := hsub (show x ∈ ball (0 : E) r by simpa using hx)
  have hyt := hsub (show y ∈ ball (0 : E) r by simpa using hy)
  have hab := hUU _ hxt.2 _ hyt.2
  have he : C.chart (C.chart.symm x * C.chart.symm y) = x+y := by
    rw [C.local_add _ _ (C.chart.map_target hxt.1) (C.chart.map_target hyt.1) hab,
      C.chart.right_inv hxt.1, C.chart.right_inv hyt.1]
  rw [← he, C.chart.left_inv hab]

def radius : ℝ := Classical.choose C.exists_inverse_ball
theorem radius_pos : 0 < C.radius := (Classical.choose_spec C.exists_inverse_ball).1
theorem ball_subset_target : ball (0 : E) C.radius ⊆ C.chart.target :=
  (Classical.choose_spec C.exists_inverse_ball).2.1
theorem inverse_add {x y : E} (hx : ‖x‖ < C.radius) (hy : ‖y‖ < C.radius)
    (hxy : ‖x+y‖ < C.radius) : C.chart.symm (x+y) = C.chart.symm x * C.chart.symm y :=
  (Classical.choose_spec C.exists_inverse_ball).2.2 x y hx hy hxy

def inverseBall : LocalAdditive.BallAddMap E (Additive H) where
  toFun x := Additive.ofMul (C.chart.symm x)
  radius := C.radius
  radius_pos := C.radius_pos
  map_zero' := C.inverse_zero
  map_add' _ _ hx hy hxy := C.inverse_add hx hy hxy

def expHom : E →+ Additive H := C.inverseBall.extensionHom
def exp (x : E) : H := (C.expHom x).toMul

@[simp] theorem exp_zero : C.exp 0 = 1 :=
  congrArg Additive.toMul C.expHom.map_zero

theorem exp_add (x y : E) : C.exp (x+y) = C.exp x * C.exp y :=
  congrArg Additive.toMul (C.expHom.map_add x y)

theorem exp_eq_inverse (x : E) (hx : ‖x‖ < C.radius) : C.exp x = C.chart.symm x :=
  congrArg Additive.toMul (C.inverseBall.extensionHom_eq x hx)

theorem exp_continuous : Continuous C.exp := by
  change Continuous (C.inverseBall.extensionHom : E → Additive H)
  apply C.inverseBall.extension_continuous
  change ContinuousAt C.chart.symm (0 : E)
  exact C.inverse_continuousAt_zero

theorem exp_injective : Set.InjOn C.exp (ball (0 : E) C.radius) := by
  intro x hx y hy h
  rw [C.exp_eq_inverse x (by simpa using hx), C.exp_eq_inverse y (by simpa using hy)] at h
  have hh := congrArg C.chart h
  simpa only [C.chart.right_inv (C.ball_subset_target hx),
    C.chart.right_inv (C.ball_subset_target hy)] using hh

end AdditiveChart
end
end Ueda.LocalExponential
