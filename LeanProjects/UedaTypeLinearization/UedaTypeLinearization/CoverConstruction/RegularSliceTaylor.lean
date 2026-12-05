module

public import UedaTypeLinearization.GeometricFramedCover
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Actual transverse Taylor coefficients and Cauchy bounds. Coefficients
are derivatives of the original holomorphic functions restricted to the
already constructed transverse discs. No Taylor or estimate background
proposition is introduced. -/

@[expose] public section
open Set Metric Filter
open scoped Topology Manifold ContDiff
namespace Ueda.Transverse
noncomputable section
set_option backward.isDefEq.respectTransparency false

def coefficient (f : ℂ → ℂ) (n : ℕ) : ℂ := (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0

@[simp] theorem coefficient_zero (f : ℂ → ℂ) : coefficient f 0 = f 0 := by
  simp [coefficient]

@[simp] theorem coefficient_one (f : ℂ → ℂ) : coefficient f 1 = deriv f 0 := by
  simp [coefficient]

theorem coefficient_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) (n : ℕ) :
    coefficient f n = coefficient g n := by
  rw [coefficient, coefficient, h.iteratedDeriv_eq n]

theorem first_coefficients_of_square_factor {f a : ℂ → ℂ}
    (h : f =ᶠ[𝓝 0] fun w => w ^ 2 * a w) (ha : DifferentiableAt ℂ a 0) :
    coefficient f 0 = 0 ∧ coefficient f 1 = 0 := by
  have hd : HasDerivAt (fun w : ℂ => w ^ 2 * a w) 0 0 := by
    convert ((hasDerivAt_id (0 : ℂ)).pow 2).mul ha.hasDerivAt using 1 <;>
      first | rfl | norm_num
  constructor
  · rw [coefficient_zero, h.eq_of_nhds]
    simp
  · rw [coefficient_one, h.deriv_eq, hd.deriv]

theorem hasSum_coefficients {f : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (ball 0 r)) {w : ℂ} (hw : w ∈ ball 0 r) :
    HasSum (fun n => coefficient f n * w ^ n) (f w) := by
  convert Complex.hasSum_taylorSeries_on_ball hf hw using 1
  funext n
  simp only [coefficient, sub_zero, smul_eq_mul]
  ring

theorem coefficient_bound {f : ℂ → ℂ} {r B : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall 0 r))
    (hB : ∀ w ∈ sphere 0 r, ‖f w‖ ≤ B) (n : ℕ) :
    ‖coefficient f n‖ ≤ B / r ^ n := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
    (hf.mono closure_ball_subset_closedBall).diffContOnCl hB
  have hn : (0 : ℝ) < n.factorial := by positivity
  calc
    ‖coefficient f n‖ = (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n f 0‖ := by
      simp [coefficient, norm_mul, norm_inv]
    _ ≤ (n.factorial : ℝ)⁻¹ * ((n.factorial : ℝ) * B / r ^ n) :=
      mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hn.le)
    _ = B / r ^ n := by field_simp

theorem hasSum_from_two {f : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (ball 0 r)) {w : ℂ} (hw : w ∈ ball 0 r)
    (hzero : coefficient f 0 = 0) (hone : coefficient f 1 = 0) :
    HasSum (fun m => coefficient f (m + 2) * w ^ (m + 2)) (f w) := by
  apply (hasSum_nat_add_iff (f := fun n => coefficient f n * w ^ n) 2).mpr
  simpa [Finset.sum_range_succ, hzero, hone] using hasSum_coefficients hf hw

variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X}

def slice (P : Extension.RegularProductChart C) (x : X) (w : ℂ) : X :=
  P.chart.symm ((P.chart x).1, w)

theorem slice_zero (P : Extension.RegularProductChart C) {x : X} (hx : x ∈ P.center) :
    slice P x 0 = x := P.projection_fixes_center hx

theorem slice_mem (P : Extension.RegularProductChart C) {x : X} (hx : x ∈ P.domain)
    {w : ℂ} (hw : w ∈ ball 0 P.fiberRadius) : slice P x w ∈ P.domain :=
  P.inverse_mem_domain ⟨hx.2.1, hw⟩

theorem normalCoordinate_slice (P : Extension.RegularProductChart C) {x : X}
    (hx : x ∈ P.domain) {w : ℂ} (hw : w ∈ ball 0 P.fiberRadius) :
    P.normalCoordinate (slice P x w) = w := by
  change (P.chart (P.chart.symm ((P.chart x).1, w))).2 = w
  rw [P.chart.right_inv (P.product_target (show ((P.chart x).1, w) ∈ P.box from ⟨hx.2.1, hw⟩))]

theorem projection_slice (P : Extension.RegularProductChart C) {x : X}
    (hx : x ∈ P.center) {w : ℂ} (hw : w ∈ ball 0 P.fiberRadius) :
    P.projection (slice P x w) = x := by
  change P.chart.symm ((P.chart (P.chart.symm ((P.chart x).1, w))).1, 0) = x
  rw [P.chart.right_inv (P.product_target
    (show ((P.chart x).1, w) ∈ P.box from ⟨hx.2.2.1, hw⟩))]
  exact slice_zero P hx

theorem slice_holomorphic (P : Extension.RegularProductChart C) {x : X}
    (hx : x ∈ P.domain) {r : ℝ} (hr : r < P.fiberRadius) :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ (slice P x) (closedBall 0 r) := by
  have hlin : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ∞
      (fun w : ℂ => ((P.chart x).1, w)) (closedBall 0 r) :=
    (contDiff_const.prodMk contDiff_id).contDiffOn.contMDiffOn
  exact P.inverse_holomorphic.comp hlin
    (fun w hw => ⟨hx.2.1, lt_of_le_of_lt hw hr⟩)

theorem slice_continuousAt_zero (P : Extension.RegularProductChart C) {x : X}
    (hx : x ∈ P.domain) : ContinuousAt (slice P x) 0 := by
  have hlin : ContinuousAt (fun w : ℂ => ((P.chart x).1, w)) 0 :=
    continuousAt_const.prodMk continuousAt_id
  exact (P.chart.symm.continuousAt (P.product_target
    (show ((P.chart x).1, (0 : ℂ)) ∈ P.box from
      ⟨hx.2.1, mem_ball_self P.fiber_pos⟩))).comp hlin

theorem slice_holomorphicAt_zero (P : Extension.RegularProductChart C) {x : X}
    (hx : x ∈ P.domain) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ (slice P x) 0 :=
  (slice_holomorphic P hx (half_lt_self P.fiber_pos)).contMDiffAt
    (closedBall_mem_nhds (0 : ℂ) (half_pos P.fiber_pos))

/-- Holomorphic functions on any ambient target containing the same
closed testing disc have the classical Taylor coefficients and bound. -/
theorem restricted_differentiable (P : Extension.RegularProductChart C) {x : X}
    (hx : x ∈ P.domain) {r : ℝ} (hr : r < P.fiberRadius)
    {V : Set X} {f : X → ℂ}
    (hf : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ f V)
    (hmap : MapsTo (slice P x) (closedBall 0 r) V) :
    DifferentiableOn ℂ (f ∘ slice P x) (closedBall 0 r) :=
  (hf.comp (slice_holomorphic P hx hr) hmap).contDiffOn.differentiableOn (by simp)

/-- A first-order conormal error gives zero constant and linear Taylor
coefficients. Ideal-square membership is converted to an actual local
holomorphic factor; zero derivatives are conclusions, not assumptions. -/
theorem first_coefficients_of_center_square
    (P : Extension.RegularProductChart C) {x : X} (hx : x ∈ P.center)
    (V : Set X) (hV : IsOpen V) (hxV : x ∈ V) (g f : X → ℂ)
    (hg : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ g V)
    (hf : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ f V)
    (hgen : Ideal.span {Main.scalarPointGerm V hV g hg x hxV} =
      centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C x)
    (hcoord : g ∘ slice P x =ᶠ[𝓝 0] id)
    (hmem : Main.scalarPointGerm V hV f hf x hxV ∈
      centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C x ^ 2) :
    coefficient (f ∘ slice P x) 0 = 0 ∧ coefficient (f ∘ slice P x) 1 = 0 := by
  obtain ⟨W, a, hW, hxW, _hWV, ha, heq⟩ :=
    exists_local_factor_of_center_power C V hV g f hg hf x hxV hgen 2 hmem
  have hzero := slice_zero P hx
  have hcont : Tendsto (slice P x) (𝓝 0) (𝓝 x) := by
    simpa only [hzero] using (slice_continuousAt_zero P hx.2).tendsto
  have he : f ∘ slice P x =ᶠ[𝓝 0] fun w => w ^ 2 * (a ∘ slice P x) w := by
    filter_upwards [hcont (hW.mem_nhds hxW), hcoord] with w hw hc
    change f (slice P x w) = _
    rw [heq hw]
    change g (slice P x w) = w at hc
    simp only [hc, Function.comp_apply]
  have haAt : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ a (slice P x 0) := by
    rw [hzero]
    exact ha.contMDiffAt (hW.mem_nhds hxW)
  apply first_coefficients_of_square_factor he
  exact (haAt.comp 0 (slice_holomorphicAt_zero P hx.2)).contDiffAt.differentiableAt (by simp)

end
end Ueda.Transverse
