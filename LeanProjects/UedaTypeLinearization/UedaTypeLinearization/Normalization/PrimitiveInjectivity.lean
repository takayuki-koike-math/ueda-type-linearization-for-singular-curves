module
public import UedaTypeLinearization.Normalization.PrimitivePeriod

/-! Least deck periods give injective convergent disc parametrizations.
This includes the center, since its only preimage is zero. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace
open scoped Topology
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace PreparedModel.LogRoot
variable {s : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} {M : PreparedModel s Ω} (R : M.LogRoot)

theorem period_dvd_of_lift_shift_eq (hp : R.IsPrimitive) (z w : logDomain) (k : ℤ)
    (hz : z.val = w.val + k * (2 * (Real.pi : ℂ) * Complex.I))
    (he : R.lift z = R.lift w) : (R.period : ℤ) ∣ k := by
  have hn (a b : logDomain) (n : ℕ)
      (hab : a.val = b.val + n * (2 * (Real.pi : ℂ) * Complex.I))
      (hL : R.lift a = R.lift b) : R.period ∣ n := by
    have ha : a = logDeckShift^[n] b := by
      apply Subtype.ext
      exact hab.trans (logShift_iterate _ _ n b).symm
    rw [ha] at hL
    rw [hp]
    exact R.minimalPeriod_dvd_of_lift_iterate_eq b n hL
  cases k with
  | ofNat n =>
    change (R.period : ℤ) ∣ (n : ℤ)
    exact Int.natCast_dvd_natCast.mpr (hn z w n (by simpa using hz) he)
  | negSucc n =>
    have hz' : w.val = z.val + (n + 1 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast at hz ⊢
      linear_combination -hz
    have hd : (R.period : ℤ) ∣ ((n + 1 : ℕ) : ℤ) := by exact_mod_cast hn w z (n + 1) hz' he.symm
    change (R.period : ℤ) ∣ -((n + 1 : ℕ) : ℤ)
    exact Int.dvd_neg.mpr hd

theorem parametrization_eq_lift (t : unitPuncture) :
    R.parametrization t.val = M.preparation.coordinateChange
      (rootPoint (R.lift ⟨R.period * Complex.log t.val, R.scaled_log_mem t⟩)) := by
  apply congrArg M.preparation.coordinateChange
  apply Prod.ext
  · have h := R.projection_value ⟨R.period * Complex.log t.val, R.scaled_log_mem t⟩
    rw [Complex.exp_natCast_mul, Complex.exp_log t.property.2] at h
    exact h.symm
  · rw [R.extension_eq t.val t.property.2]
    exact M.liftFunction_apply R.lift ⟨R.period * Complex.log t.val, R.scaled_log_mem t⟩

theorem parametrization_puncture_injective (hp : R.IsPrimitive)
    (t u : unitPuncture) (he : R.parametrization t.val = R.parametrization u.val) : t = u := by
  let z : logDomain := ⟨R.period * Complex.log t.val, R.scaled_log_mem t⟩
  let w : logDomain := ⟨R.period * Complex.log u.val, R.scaled_log_mem u⟩
  have hL : R.lift z = R.lift w := by
    rw [R.parametrization_eq_lift t, R.parametrization_eq_lift u] at he
    have hpnt := M.preparation.coordinateChange.injective he
    apply Subtype.ext
    exact Prod.ext (Subtype.ext (congrArg (fun q : ℂ × ℂ => q.1) hpnt))
      (congrArg (fun q : ℂ × ℂ => q.2) hpnt)
  have ha0 : (M.radius : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt M.radius_pos
  have hexp : Complex.exp z.val = Complex.exp w.val := by
    apply mul_left_cancel₀ ha0
    rw [← R.projection_value z, ← R.projection_value w, hL]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  obtain ⟨m, hm⟩ := R.period_dvd_of_lift_shift_eq hp z w k hk hL
  have hn0 : (R.period : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt R.period_pos
  have hlogs : Complex.log t.val = Complex.log u.val + m * (2 * (Real.pi : ℂ) * Complex.I) := by
    apply mul_left_cancel₀ hn0
    change (R.period : ℂ) * Complex.log t.val = _ at hk
    rw [hm, Int.cast_mul, Int.cast_natCast] at hk
    calc
      (R.period : ℂ) * Complex.log t.val =
        R.period * Complex.log u.val + (R.period * m) * (2 * (Real.pi : ℂ) * Complex.I) := hk
      _ = _ := by ring
  apply Subtype.ext
  rw [← Complex.exp_log t.property.2, ← Complex.exp_log u.property.2]
  exact Complex.exp_eq_exp_iff_exists_int.mpr ⟨m, hlogs⟩

theorem parametrization_eq_zero_iff (t : ℂ) : R.parametrization t = 0 ↔ t = 0 := by
  constructor
  · intro ht
    have hpnt := M.preparation.coordinateChange.injective
      (ht.trans (map_zero M.preparation.coordinateChange).symm)
    have hx : (M.radius : ℂ) * t ^ R.period = 0 := congrArg Prod.fst hpnt
    have ha0 : (M.radius : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt M.radius_pos
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hx).resolve_left ha0)
  · rintro rfl
    exact R.parametrization_zero

theorem parametrization_injective (hp : R.IsPrimitive) :
    Set.InjOn R.parametrization (ball 0 1) := by
  intro t ht u hu he
  by_cases ht0 : t = 0
  · subst t
    rw [R.parametrization_zero] at he
    exact ((R.parametrization_eq_zero_iff u).mp he.symm).symm
  · have hu0 : u ≠ 0 := by
      intro hu0
      rw [hu0, R.parametrization_zero] at he
      exact ht0 ((R.parametrization_eq_zero_iff t).mp he)
    exact congrArg Subtype.val (R.parametrization_puncture_injective hp
      ⟨t, mem_ball_zero_iff.mp ht, ht0⟩ ⟨u, mem_ball_zero_iff.mp hu, hu0⟩ he)

end PreparedModel.LogRoot
end
end Ueda.Normalization
