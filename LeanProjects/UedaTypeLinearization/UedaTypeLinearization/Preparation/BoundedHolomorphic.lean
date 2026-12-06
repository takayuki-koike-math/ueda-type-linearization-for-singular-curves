module
public import UedaTypeLinearization.Background.HolomorphicUniformLimit
public import UedaTypeLinearization.Background.ReducedCurveGeometry
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! The Banach algebra of bounded analytic functions on an open subset of C².
Completeness uses the previously proved holomorphic uniform-limit theorem
and the existing C04 input, with no new accepted premise. -/
@[expose] public section
open Set Filter TopologicalSpace
open scoped Topology ContDiff BoundedContinuousFunction Classical
namespace Ueda.Preparation
noncomputable section
set_option backward.isDefEq.respectTransparency false

def extend {U : Opens (ℂ × ℂ)} (f : U →ᵇ ℂ) (z : ℂ × ℂ) : ℂ :=
  if h : z ∈ U then f ⟨z, h⟩ else 0

@[simp] theorem extend_mem {U : Opens (ℂ × ℂ)} (f : U →ᵇ ℂ) (z : ℂ × ℂ) (hz : z ∈ U) :
    extend f z = f ⟨z, hz⟩ := dif_pos hz

def analyticAlgebra (U : Opens (ℂ × ℂ)) : Subalgebra ℂ (U →ᵇ ℂ) where
  carrier := {f | AnalyticOnNhd ℂ (extend f) U}
  algebraMap_mem' c := by
    apply (show AnalyticOnNhd ℂ (fun _ : ℂ × ℂ => c) (U : Set _) from analyticOnNhd_const).congr U.isOpen
    intro z hz
    change z ∈ U at hz
    simp [extend, hz]
  add_mem' hf hg := (hf.add hg).congr U.isOpen (fun z hz => by
    change z ∈ U at hz
    simp [extend, hz])
  mul_mem' hf hg := (hf.mul hg).congr U.isOpen (fun z hz => by
    change z ∈ U at hz
    simp [extend, hz])
  zero_mem' := by
    apply (show AnalyticOnNhd ℂ (fun _ : ℂ × ℂ => (0 : ℂ)) (U : Set _) from analyticOnNhd_const).congr U.isOpen
    intro z hz
    change z ∈ U at hz
    simp [extend, hz]
  one_mem' := by
    apply (show AnalyticOnNhd ℂ (fun _ : ℂ × ℂ => (1 : ℂ)) (U : Set _) from analyticOnNhd_const).congr U.isOpen
    intro z hz
    change z ∈ U at hz
    simp [extend, hz]

abbrev BoundedHolomorphic (U : Opens (ℂ × ℂ)) := ↥(analyticAlgebra U)

namespace BoundedHolomorphic
variable {U : Opens (ℂ × ℂ)}

def function (f : BoundedHolomorphic U) : ℂ × ℂ → ℂ := extend f.val

theorem analytic (f : BoundedHolomorphic U) : AnalyticOnNhd ℂ f.function U := f.property

@[simp] theorem function_apply (f : BoundedHolomorphic U) (z : U) :
    f.function z = f.val z := extend_mem _ _ z.property

theorem norm_apply_le (f : BoundedHolomorphic U) (z : U) : ‖f.function z‖ ≤ ‖f‖ :=
  (function_apply f z) ▸ f.val.norm_coe_le_norm z

theorem function_add (f g : BoundedHolomorphic U) {z : ℂ × ℂ} (hz : z ∈ U) :
    (f + g).function z = f.function z + g.function z := by simp [function, extend, hz]

theorem function_mul (f g : BoundedHolomorphic U) {z : ℂ × ℂ} (hz : z ∈ U) :
    (f * g).function z = f.function z * g.function z := by simp [function, extend, hz]

theorem function_sub (f g : BoundedHolomorphic U) {z : ℂ × ℂ} (hz : z ∈ U) :
    (f - g).function z = f.function z - g.function z := by simp [function, extend, hz]

theorem function_zero {z : ℂ × ℂ} (hz : z ∈ U) : (0 : BoundedHolomorphic U).function z = 0 := by
  simp [function, extend, hz]

theorem function_one {z : ℂ × ℂ} (hz : z ∈ U) : (1 : BoundedHolomorphic U).function z = 1 := by
  simp [function, extend, hz]

theorem function_pow (f : BoundedHolomorphic U) (n : ℕ) {z : ℂ × ℂ} (hz : z ∈ U) :
    (f ^ n).function z = f.function z ^ n := by
  induction n with
  | zero => simp only [pow_zero, function_one hz]
  | succ n ih => rw [pow_succ, function_mul _ _ hz, ih, pow_succ]

theorem function_add_all (f g : BoundedHolomorphic U) :
    (f + g).function = f.function + g.function := by
  funext z
  by_cases hz : z ∈ U <;> simp [function, extend, hz]

theorem function_smul_all (c : ℂ) (f : BoundedHolomorphic U) :
    (c • f).function = c • f.function := by
  funext z
  by_cases hz : z ∈ U <;> simp [function, extend, hz]

theorem function_mul_all (f g : BoundedHolomorphic U) :
    (f * g).function = f.function * g.function := by
  funext z
  by_cases hz : z ∈ U <;> simp [function, extend, hz]

@[ext] theorem ext {f g : BoundedHolomorphic U}
    (h : ∀ z ∈ U, f.function z = g.function z) : f = g := by
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro z
  simpa only [function_apply] using h z z.property

def ofFun (f : ℂ × ℂ → ℂ) (hf : AnalyticOnNhd ℂ f U)
    (M : ℝ) (hb : ∀ z ∈ U, ‖f z‖ ≤ M) : BoundedHolomorphic U :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun z : U => f z)
    hf.continuousOn.restrict M (fun z => hb z z.property),
    hf.congr U.isOpen (fun z hz => by
      change z ∈ U at hz
      simp [extend, hz])⟩

theorem ofFun_apply (f : ℂ × ℂ → ℂ) (hf : AnalyticOnNhd ℂ f U)
    (M : ℝ) (hb : ∀ z ∈ U, ‖f z‖ ≤ M) {z : ℂ × ℂ} (hz : z ∈ U) :
    (ofFun f hf M hb).function z = f z := by simp [ofFun, function, extend, hz]

theorem ofFun_norm_le (f : ℂ × ℂ → ℂ) (hf : AnalyticOnNhd ℂ f U)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ z ∈ U, ‖f z‖ ≤ M) :
    ‖ofFun f hf M hb‖ ≤ M :=
  (BoundedContinuousFunction.norm_le hM).mpr (fun z => hb z z.property)

end BoundedHolomorphic

theorem analyticAlgebra_isClosed (hA : Background.PlaneHolomorphicAnalytic)
    (U : Opens (ℂ × ℂ)) : IsClosed (analyticAlgebra U : Set (U →ᵇ ℂ)) := by
  apply IsSeqClosed.isClosed
  intro f g hf hlim
  have hu := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim
  have hv : TendstoUniformlyOn (fun n => extend (f n)) (extend g) atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hu ε hε] with n hn
    intro z hz
    simpa only [extend_mem _ _ hz] using hn ⟨z, hz⟩
  exact hA U U.isOpen (extend g) (holomorphic_locally_uniform_limit_contDiff U.isOpen
    (fun n => (hf n).contDiffOn_of_completeSpace) hv.tendstoLocallyUniformlyOn)

theorem boundedHolomorphicComplete (hA : Background.PlaneHolomorphicAnalytic)
    (U : Opens (ℂ × ℂ)) : CompleteSpace (BoundedHolomorphic U) :=
  (analyticAlgebra_isClosed hA U).completeSpace_coe

end
end Ueda.Preparation
