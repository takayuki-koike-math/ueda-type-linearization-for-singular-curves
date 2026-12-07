module
public import UedaTypeLinearization.Normalization.ParametrizedDisc

/-! The constructed holomorphic discs pass through every nearby curve point.
Each disc also passes through the singular center; coverage is proved. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace
open scoped Topology
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Extension

theorem logarithmicParameter_surjective (a : ℝ) (ha : 0 < a)
    (x : baseDisc a) (hx : x.val ≠ 0) :
    ∃ u : logDomain, logarithmicParameter a ha u = x := by
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ha
  have hnorm : ‖x.val / (a : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, div_lt_one ha]
    exact mem_ball_zero_iff.mp x.property
  let t : unitPuncture := ⟨x.val / (a : ℂ), hnorm, div_ne_zero hx ha0⟩
  obtain ⟨u, hu⟩ := surjective_puncturedExp t
  refine ⟨u, Subtype.ext ?_⟩
  change (a : ℂ) * Complex.exp u.val = x.val
  have he : Complex.exp u.val = x.val / (a : ℂ) := congrArg Subtype.val hu
  rw [he]
  field_simp

namespace PreparedModel
variable {s : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} (M : PreparedModel s Ω)

theorem fixed_root_hits (R : M.LogRoot) (u : logDomain) (e : RootSpace M.family)
    (hR : R.lift u = e)
    (he : rootProjection M.family e = logarithmicParameter M.radius M.radius_pos u) :
    ∃ t : ℂ, t ∈ ball 0 1 ∧
      R.parametrization t = M.preparation.coordinateChange (rootPoint e) := by
  have hn : (0 : ℝ) < R.period := by exact_mod_cast R.period_pos
  have hn0 : (R.period : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt R.period_pos
  let v : logDomain := ⟨u.val / R.period, by
    change (u.val / (R.period : ℂ)).re < 0
    simpa using div_neg_of_neg_of_pos u.property hn⟩
  have hv : (R.period : ℂ) * v.val = u.val := by
    dsimp only [v]
    field_simp
  let t : ℂ := Complex.exp v.val
  have ht : t ∈ ball 0 (1 : ℝ) := mem_ball_zero_iff.mpr (puncturedExp v).property.1
  have hx : (M.radius : ℂ) * t ^ R.period = e.val.1.val := by
    change (M.radius : ℂ) * (Complex.exp v.val) ^ R.period = e.val.1.val
    rw [← Complex.exp_natCast_mul, hv]
    exact (congrArg Subtype.val he).symm
  have hy : R.extension t = e.val.2 := by
    rw [R.extension_eq t (Complex.exp_ne_zero v.val)]
    rw [R.ramifiedFunction_exp v, hv]
    change M.liftFunction R.lift u.val = e.val.2
    rw [M.liftFunction_apply]
    exact congrArg (fun w : RootSpace M.family => w.val.2) hR
  refine ⟨t, ht, ?_⟩
  exact congrArg M.preparation.coordinateChange (Prod.ext hx hy)

theorem logarithmic_root_hits (u : logDomain) (e : RootSpace M.family)
    (he : rootProjection M.family e = logarithmicParameter M.radius M.radius_pos u) :
    ∃ (R : M.LogRoot) (t : ℂ), t ∈ ball 0 1 ∧
      R.parametrization t = M.preparation.coordinateChange (rootPoint e) := by
  obtain ⟨R, hR⟩ := M.exists_logRoot_at u e he
  obtain ⟨t, ht, heq⟩ := M.fixed_root_hits R u e hR he
  exact ⟨R, t, ht, heq⟩

theorem discs_cover (e : RootSpace M.family) :
    ∃ (R : M.LogRoot) (t : ℂ), t ∈ ball 0 1 ∧
      R.parametrization t = M.preparation.coordinateChange (rootPoint e) := by
  by_cases hx : e.val.1.val = 0
  · have he : e = M.origin := M.central_fibre e (Subtype.ext hx)
    obtain ⟨R⟩ := M.logRoot_nonempty
    refine ⟨R, 0, mem_ball_self (by norm_num), ?_⟩
    rw [R.parametrization_zero, he]
    change (0 : ℂ × ℂ) = M.preparation.coordinateChange 0
    exact (map_zero M.preparation.coordinateChange).symm
  · obtain ⟨u, hu⟩ := logarithmicParameter_surjective M.radius M.radius_pos e.val.1 hx
    exact M.logarithmic_root_hits u e hu.symm

end PreparedModel
end
end Ueda.Normalization
