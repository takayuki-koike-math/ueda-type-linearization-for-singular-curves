module
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Tactic

/-! An actual locally additive and locally isometric chart on R/Z.
The metric is the quotient (arc-length) metric, not the chordal metric. -/
@[expose] public section
open Set
namespace Ueda.FlatTorus
noncomputable section

def exponential : OpenPartialHomeomorph ℝ UnitAddCircle :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (-1 / 2)).restr (Ioo (-1 / 8) (1 / 8))

theorem exponential_apply (x : ℝ) : exponential x = (x : UnitAddCircle) := rfl

theorem exponential_source : exponential.source = Ioo (-1 / 8) (1 / 8) := by
  ext x
  change (x ∈ Ioo (-1 / 2) (-1 / 2 + 1) ∧ x ∈ interior (Ioo (-1 / 8) (1 / 8))) ↔ _
  rw [isOpen_Ioo.interior_eq]
  constructor
  · exact And.right
  · intro h
    exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, h⟩

def logChart : OpenPartialHomeomorph UnitAddCircle ℝ := exponential.symm

theorem logChart_bounds {a : UnitAddCircle} (ha : a ∈ logChart.source) :
    logChart a ∈ Ioo (-1 / 8) (1 / 8) := by
  rw [← exponential_source]
  exact logChart.map_source ha

theorem coe_logChart {a : UnitAddCircle} (ha : a ∈ logChart.source) :
    ((logChart a : ℝ) : UnitAddCircle) = a :=
  logChart.left_inv ha

theorem zero_mem_logChart : (0 : UnitAddCircle) ∈ logChart.source := by
  have h : (0 : ℝ) ∈ exponential.source := by rw [exponential_source]; norm_num
  exact exponential.map_source h

theorem logChart_zero : logChart 0 = 0 := by
  have h : (0 : ℝ) ∈ exponential.source := by rw [exponential_source]; norm_num
  exact exponential.left_inv h

theorem logChart_add {a b : UnitAddCircle} (ha : a ∈ logChart.source)
    (hb : b ∈ logChart.source) (hab : a + b ∈ logChart.source) :
    logChart (a + b) = logChart a + logChart b := by
  have h₁ := logChart_bounds ha
  have h₂ := logChart_bounds hb
  have h₃ := logChart_bounds hab
  have hx : logChart (a + b) ∈ Ico (-1 / 2) (-1 / 2 + 1) :=
    ⟨by linarith [h₃.1], by linarith [h₃.2]⟩
  have hy : logChart a + logChart b ∈ Ico (-1 / 2) (-1 / 2 + 1) :=
    ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2, h₂.2]⟩
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) hx hy).mp
  rw [QuotientAddGroup.mk_add, coe_logChart ha, coe_logChart hb, coe_logChart hab]

theorem logChart_distance {a b : UnitAddCircle} (ha : a ∈ logChart.source)
    (hb : b ∈ logChart.source) : dist a b = ‖logChart a - logChart b‖ := by
  have h₁ := logChart_bounds ha
  have h₂ := logChart_bounds hb
  calc
    dist a b = ‖((logChart a - logChart b : ℝ) : UnitAddCircle)‖ := by
      rw [dist_eq_norm, QuotientAddGroup.mk_sub, coe_logChart ha, coe_logChart hb]
    _ = ‖logChart a - logChart b‖ := by
      rw [Real.norm_eq_abs]
      apply (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num)).mpr
      rw [abs_one]
      exact abs_le.mpr ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩

end
end Ueda.FlatTorus
