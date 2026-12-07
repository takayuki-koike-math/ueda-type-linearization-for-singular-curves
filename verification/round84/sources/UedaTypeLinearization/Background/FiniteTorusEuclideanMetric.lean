module
public import UedaTypeLinearization.Background.UnitCircleEuclideanChart

/-! An L² product of quotient circle metrics is invariant and exactly
Euclidean in the explicitly constructed additive local chart. -/
@[expose] public section
open Set
namespace Ueda.FlatTorus
noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev Torus (n : ℕ) := PiLp 2 (fun _ : Fin n => UnitAddCircle)

def torusChart (n : ℕ) : OpenPartialHomeomorph (Torus n) (EuclideanSpace ℝ (Fin n)) :=
  ((PiLp.homeomorph 2 (fun _ : Fin n => UnitAddCircle)).toOpenPartialHomeomorph.trans
    (OpenPartialHomeomorph.pi (fun _ : Fin n => logChart))).trans
    (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).symm.toOpenPartialHomeomorph

theorem torusChart_apply (n : ℕ) (a : Torus n) (i : Fin n) :
    (torusChart n a).ofLp i = logChart (a.ofLp i) := rfl

theorem torusChart_source (n : ℕ) :
    (torusChart n).source = {a | ∀ i, a.ofLp i ∈ logChart.source} := by
  ext a
  simp [torusChart, OpenPartialHomeomorph.pi]
  rfl

theorem torusChart_zero_mem (n : ℕ) : (0 : Torus n) ∈ (torusChart n).source := by
  rw [torusChart_source]
  exact fun _ => zero_mem_logChart

theorem torusChart_zero (n : ℕ) : torusChart n 0 = 0 := by
  ext i
  exact logChart_zero

theorem torusChart_add {n : ℕ} {a b : Torus n} (ha : a ∈ (torusChart n).source)
    (hb : b ∈ (torusChart n).source) (hab : a + b ∈ (torusChart n).source) :
    torusChart n (a + b) = torusChart n a + torusChart n b := by
  rw [torusChart_source] at ha hb hab
  ext i
  exact logChart_add (ha i) (hb i) (hab i)

theorem torusChart_distance {n : ℕ} {a b : Torus n}
    (ha : a ∈ (torusChart n).source) (hb : b ∈ (torusChart n).source) :
    dist a b = ‖torusChart n a - torusChart n b‖ := by
  rw [torusChart_source] at ha hb
  rw [dist_eq_norm, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  exact (show ‖(a - b).ofLp i‖ = dist (a.ofLp i) (b.ofLp i) by
    rw [dist_eq_norm]; rfl).trans (logChart_distance (ha i) (hb i))

theorem torus_distance_invariant {n : ℕ} (a b c : Torus n) :
    dist (a + c) (b + c) = dist a b := dist_add_right a b c

instance torus_compact (n : ℕ) : CompactSpace (Torus n) :=
  (PiLp.homeomorph 2 (fun _ : Fin n => UnitAddCircle)).symm.compactSpace

end
end Ueda.FlatTorus
