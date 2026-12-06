module
public import UedaTypeLinearization.Preparation.BoundedHolomorphic
public import UedaTypeLinearization.Preparation.SlopeAlgebra

/-! Actual bounded Taylor division operators on a single Banach algebra.
Their norm bounds are enough for the Weierstrass contraction. -/
@[expose] public section
open Set Filter Metric TopologicalSpace
open scoped Topology
namespace Ueda.Preparation
noncomputable section
open Extension BoundedHolomorphic
set_option backward.isDefEq.respectTransparency false

def polydisc (R r : ℝ) : Opens (ℂ × ℂ) :=
  ⟨planePolydisc R r, isOpen_ball.prod isOpen_ball⟩

abbrev Hol (R r : ℝ) := BoundedHolomorphic (polydisc R r)

theorem hol_slice_analytic {R r : ℝ} (f : Hol R r) {x : ℂ} (hx : x ∈ ball 0 R) :
    AnalyticOnNhd ℂ (fun y => f.function (x, y)) (ball 0 r) :=
  f.analytic.comp (analyticOnNhd_const.prod analyticOnNhd_id) (fun _ hy => ⟨hx, hy⟩)

def slope (hA : Background.PlaneHolomorphicAnalytic) {R r : ℝ} (hr : 0 < r)
    (f : Hol R r) : Hol R r :=
  ofFun (ySlope f.function) (analyticOnNhd_ySlope hA hr _ f.analytic) ((2 / r) * ‖f‖)
    (fun z hz => norm_dslope_le_of_bound hr (hol_slice_analytic f hz.1)
      (fun y hy => f.norm_apply_le ⟨(z.1, y), hz.1, hy⟩) hz.2)

theorem slope_apply (hA : Background.PlaneHolomorphicAnalytic) {R r : ℝ} (hr : 0 < r)
    (f : Hol R r) {z : ℂ × ℂ} (hz : z ∈ planePolydisc R r) :
    (slope hA hr f).function z = ySlope f.function z :=
  ofFun_apply _ _ _ _ hz

theorem norm_slope_le (hA : Background.PlaneHolomorphicAnalytic) {R r : ℝ} (hr : 0 < r)
    (f : Hol R r) : ‖slope hA hr f‖ ≤ (2 / r) * ‖f‖ :=
  ofFun_norm_le _ _ _ (by positivity) _

def slopeLinearMap (hA : Background.PlaneHolomorphicAnalytic) {R r : ℝ} (hr : 0 < r) :
    Hol R r →ₗ[ℂ] Hol R r where
  toFun := slope hA hr
  map_add' f g := by
    apply BoundedHolomorphic.ext
    intro z hz
    rw [slope_apply hA hr _ hz, function_add _ _ hz,
      slope_apply hA hr _ hz, slope_apply hA hr _ hz, function_add_all]
    exact dslope_add _ _ ((hol_slice_analytic f hz.1) 0 (mem_ball_self hr)).differentiableAt
      ((hol_slice_analytic g hz.1) 0 (mem_ball_self hr)).differentiableAt z.2
  map_smul' c f := by
    apply BoundedHolomorphic.ext
    intro z hz
    rw [slope_apply hA hr _ hz, function_smul_all, function_smul_all]
    change dslope (c • (fun y => f.function (z.1, y))) 0 z.2 = c • _
    rw [slope_apply hA hr _ hz]
    exact dslope_smul c _ ((hol_slice_analytic f hz.1) 0 (mem_ball_self hr)).differentiableAt z.2

def slopeOperator (hA : Background.PlaneHolomorphicAnalytic) {R r : ℝ} (hr : 0 < r) :
    Hol R r →L[ℂ] Hol R r :=
  (slopeLinearMap hA hr).mkContinuous (2 / r) (norm_slope_le hA hr)

theorem norm_slopeOperator_le (hA : Background.PlaneHolomorphicAnalytic)
    {R r : ℝ} (hr : 0 < r) : ‖slopeOperator hA (R := R) hr‖ ≤ 2 / r :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

def tailOperator (hA : Background.PlaneHolomorphicAnalytic) {R r : ℝ} (hr : 0 < r) :
    ℕ → (Hol R r →L[ℂ] Hol R r)
  | 0 => ContinuousLinearMap.id ℂ _
  | n + 1 => (tailOperator hA hr n).comp (slopeOperator hA hr)

theorem tailOperator_apply (hA : Background.PlaneHolomorphicAnalytic)
    {R r : ℝ} (hr : 0 < r) (n : ℕ) (f : Hol R r) {z : ℂ × ℂ}
    (hz : z ∈ planePolydisc R r) :
    (tailOperator hA hr n f).function z = (ySlope^[n] f.function) z := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    change (tailOperator hA hr n (slope hA hr f)).function z = _
    rw [ih, Function.iterate_succ_apply]
    exact iterate_ySlope_congr hr (fun w hw => slope_apply hA hr f hw) n hz

theorem norm_tailOperator_le (hA : Background.PlaneHolomorphicAnalytic)
    {R r : ℝ} (hr : 0 < r) (n : ℕ) :
    ‖tailOperator hA (R := R) hr n‖ ≤ (2 / r) ^ n := by
  induction n with
  | zero => simpa only [tailOperator, pow_zero] using ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := Hol R r)
  | succ n ih =>
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul ih (norm_slopeOperator_le hA hr) (norm_nonneg _) (by positivity)).trans_eq
        (pow_succ _ n).symm)

def yCoordinate {R r : ℝ} (hr : 0 < r) : Hol R r :=
  ofFun Prod.snd analyticOnNhd_snd r (fun z hz =>
    le_of_lt (by simpa only [mem_ball, dist_zero_right] using hz.2))

theorem yCoordinate_apply {R r : ℝ} (hr : 0 < r) {z : ℂ × ℂ}
    (hz : z ∈ planePolydisc R r) : (yCoordinate (R := R) hr).function z = z.2 :=
  ofFun_apply _ _ _ _ hz

theorem slope_mul_yCoordinate (hA : Background.PlaneHolomorphicAnalytic)
    {R r : ℝ} (hr : 0 < r) (f : Hol R r) :
    slope hA hr (yCoordinate hr * f) = f := by
  apply BoundedHolomorphic.ext
  intro z hz
  rw [slope_apply hA hr _ hz]
  have he : (fun y => (yCoordinate hr * f).function (z.1, y)) =ᶠ[𝓝 (0 : ℂ)]
      (fun y => y * f.function (z.1, y)) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hr] with y hy
    rw [function_mul (yCoordinate hr) f (show (z.1, y) ∈ polydisc R r from ⟨hz.1, hy⟩),
      yCoordinate_apply hr (show (z.1, y) ∈ planePolydisc R r from ⟨hz.1, hy⟩)]
  have hp : (yCoordinate hr * f).function z = z.2 * f.function z := by
    rw [function_mul _ _ hz, yCoordinate_apply hr hz]
  exact (dslope_congr_at_zero he hp).trans
    (dslope_mul_coordinate _ ((hol_slice_analytic f hz.1) 0 (mem_ball_self hr)).differentiableAt z.2)

theorem tailOperator_mul_pow (hA : Background.PlaneHolomorphicAnalytic)
    {R r : ℝ} (hr : 0 < r) (n : ℕ) (f : Hol R r) :
    tailOperator hA hr n (yCoordinate hr ^ n * f) = f := by
  induction n with
  | zero => simp [tailOperator]
  | succ n ih =>
    change tailOperator hA hr n (slope hA hr (_ * f)) = f
    rw [pow_succ', mul_assoc, slope_mul_yCoordinate, ih]

end
end Ueda.Preparation
