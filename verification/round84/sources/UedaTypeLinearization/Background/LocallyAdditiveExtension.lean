module
public import UedaTypeLinearization.Background.FlatLieGeometry
public import Mathlib.Topology.Instances.RealVectorSpace

/-! A locally additive map on a real normed space extends uniquely to an
additive map by dyadic subdivision. Continuity at zero is preserved.
These are algebraic/topological proofs, with no named background input. -/
@[expose] public section
open Set Filter Metric
open scoped Topology
namespace Ueda.LocalAdditive
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G : Type*} [AddCommGroup G]

def shrink (n : ℕ) (x : E) : E := (2⁻¹ : ℝ)^n • x

@[simp] theorem shrink_zero (x : E) : shrink 0 x = x := by simp [shrink]
@[simp] theorem shrink_add (n : ℕ) (x y : E) : shrink n (x+y) = shrink n x + shrink n y := by
  simp [shrink, smul_add]
@[simp] theorem shrink_zero_vector (n : ℕ) : shrink n (0 : E) = 0 := by simp [shrink]

theorem shrink_double (n : ℕ) (x : E) : shrink (n+1) x + shrink (n+1) x = shrink n x := by
  simp only [shrink, ← add_smul]
  congr 1
  rw [pow_succ]
  ring

theorem norm_shrink (n : ℕ) (x : E) : ‖shrink n x‖ = (2⁻¹ : ℝ)^n * ‖x‖ := by
  rw [shrink, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by norm_num) _)]

theorem norm_shrink_succ_le (n : ℕ) (x : E) : ‖shrink (n+1) x‖ ≤ ‖shrink n x‖ := by
  rw [norm_shrink, norm_shrink, pow_succ]
  have hp : 0 ≤ (2⁻¹ : ℝ)^n := pow_nonneg (by norm_num) _
  have hx := norm_nonneg x
  nlinarith

theorem norm_shrink_le {n m : ℕ} (hnm : n ≤ m) (x : E) : ‖shrink m x‖ ≤ ‖shrink n x‖ := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (norm_shrink_succ_le k x).trans ih

theorem shrink_tendsto (x : E) : Tendsto (fun n => shrink n x) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2⁻¹ : ℝ) < 1)).smul_const x
  simpa [shrink] using h

theorem exists_small (r : ℝ) (hr : 0 < r) (x : E) : ∃ n, ‖shrink n x‖ < r := by
  have h := (shrink_tendsto x).eventually (ball_mem_nhds (0 : E) hr)
  simpa [mem_ball, dist_zero_right] using h.exists

theorem nsmul_shrink (n : ℕ) (x : E) : (2^n : ℕ) • shrink n x = x := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, shrink, smul_smul]
  have h : ((2^n : ℕ) : ℝ) * (2⁻¹ : ℝ)^n = 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
    norm_num
  rw [h, one_smul]

/-- Data of a locally additive map on a specified ball. This is constructed
from local group charts below, not taken as an external theorem. -/
structure BallAddMap (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G] where
  toFun : E → G
  radius : ℝ
  radius_pos : 0 < radius
  map_zero' : toFun 0 = 0
  map_add' : ∀ x y, ‖x‖ < radius → ‖y‖ < radius → ‖x+y‖ < radius →
    toFun (x+y) = toFun x + toFun y

instance : CoeFun (BallAddMap E G) (fun _ => E → G) := ⟨BallAddMap.toFun⟩

namespace BallAddMap
variable (A : BallAddMap E G)

@[simp] theorem map_zero : A 0 = 0 := A.map_zero'

def candidate (n : ℕ) (x : E) : G := (2^n : ℕ) • A (shrink n x)

theorem candidate_succ (n : ℕ) (x : E) (hn : ‖shrink n x‖ < A.radius) :
    A.candidate (n+1) x = A.candidate n x := by
  have hs : ‖shrink (n+1) x‖ < A.radius := (norm_shrink_succ_le n x).trans_lt hn
  have ha := A.map_add' (shrink (n+1) x) (shrink (n+1) x) hs hs
    (by simpa only [shrink_double] using hn)
  rw [shrink_double] at ha
  simp only [candidate, pow_succ, mul_nsmul, two_nsmul]
  rw [ha, nsmul_add]

theorem candidate_stable {n m : ℕ} (hnm : n ≤ m) (x : E)
    (hn : ‖shrink n x‖ < A.radius) : A.candidate m x = A.candidate n x := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
      exact (A.candidate_succ k x ((norm_shrink_le hk x).trans_lt hn)).trans ih

def index (x : E) : ℕ := Classical.choose (exists_small A.radius A.radius_pos x)

theorem index_small (x : E) : ‖shrink (A.index x) x‖ < A.radius :=
  Classical.choose_spec (exists_small A.radius A.radius_pos x)

def extension (x : E) : G := A.candidate (A.index x) x

theorem extension_eq_candidate (n : ℕ) (x : E) (hn : ‖shrink n x‖ < A.radius) :
    A.extension x = A.candidate n x := by
  exact (A.candidate_stable (le_max_right n (A.index x)) x (A.index_small x)).symm.trans
    (A.candidate_stable (le_max_left n (A.index x)) x hn)

theorem extension_eq (x : E) (hx : ‖x‖ < A.radius) : A.extension x = A x := by
  simpa [candidate] using A.extension_eq_candidate 0 x (by simpa using hx)

@[simp] theorem extension_zero : A.extension 0 = 0 := by
  rw [A.extension_eq 0 (by simpa using A.radius_pos), A.map_zero]

theorem extension_add (x y : E) : A.extension (x+y) = A.extension x + A.extension y := by
  let n := max (A.index x) (max (A.index y) (A.index (x+y)))
  have hx : ‖shrink n x‖ < A.radius :=
    (norm_shrink_le (le_max_left _ _) x).trans_lt (A.index_small x)
  have hy : ‖shrink n y‖ < A.radius :=
    (norm_shrink_le ((le_max_left _ _).trans (le_max_right _ _)) y).trans_lt (A.index_small y)
  have hxy : ‖shrink n (x+y)‖ < A.radius :=
    (norm_shrink_le ((le_max_right _ _).trans (le_max_right _ _)) (x+y)).trans_lt (A.index_small (x+y))
  rw [A.extension_eq_candidate n (x+y) hxy, A.extension_eq_candidate n x hx,
    A.extension_eq_candidate n y hy]
  simp only [candidate, shrink_add]
  rw [A.map_add' _ _ hx hy (by simpa using hxy), nsmul_add]

def extensionHom : E →+ G where
  toFun := A.extension
  map_zero' := A.extension_zero
  map_add' := A.extension_add

theorem extensionHom_eq (x : E) (hx : ‖x‖ < A.radius) : A.extensionHom x = A x := A.extension_eq x hx

theorem extension_continuous [TopologicalSpace G] [IsTopologicalAddGroup G]
    (hA : ContinuousAt A 0) : Continuous A.extensionHom := by
  apply continuous_of_continuousAt_zero
  apply hA.congr
  filter_upwards [ball_mem_nhds (0 : E) A.radius_pos] with x hx
  exact (A.extensionHom_eq x (by simpa [mem_ball] using hx)).symm

end BallAddMap

theorem hom_eq_of_local_eq (f g : E →+ G) (r : ℝ) (hr : 0 < r)
    (h : ∀ x, ‖x‖ < r → f x = g x) : f = g := by
  ext x
  obtain ⟨n,hn⟩ := exists_small r hr x
  calc
    f x = f ((2^n : ℕ) • shrink n x) := by rw [nsmul_shrink]
    _ = (2^n : ℕ) • f (shrink n x) := f.map_nsmul _ _
    _ = (2^n : ℕ) • g (shrink n x) := by rw [h _ hn]
    _ = g ((2^n : ℕ) • shrink n x) := (g.map_nsmul _ _).symm
    _ = g x := by rw [nsmul_shrink]

end
end Ueda.LocalAdditive
