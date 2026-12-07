module
public import UedaTypeLinearization.Normalization.FiniteDiscResolution

/-! Distinct primitive discs can represent the same branch. We compare their
actual images: meeting away from the center forces equality of the images. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace Topology
open scoped Topology
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem logarithmicParameter_int_shift (a : ℝ) (ha : 0 < a) (k : ℤ) (z : logDomain) :
    logarithmicParameter a ha (logShift (k * (2 * (Real.pi : ℂ) * Complex.I)) (by simp) z) =
      logarithmicParameter a ha z := by
  apply Subtype.ext
  change (a : ℂ) * Complex.exp (z.val + k * (2 * (Real.pi : ℂ) * Complex.I)) = _
  rw [(Complex.exp_periodic.int_mul k) z.val]
  rfl

namespace PreparedModel.LogRoot
variable {s : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} {M : PreparedModel s Ω}

theorem lift_range_eq_of_meet (R K : M.LogRoot) (u v : logDomain)
    (h : R.lift u = K.lift v) : Set.range R.lift = Set.range K.lift := by
  have ha0 : (M.radius : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt M.radius_pos
  have he : Complex.exp v.val = Complex.exp u.val := by
    apply mul_left_cancel₀ ha0
    rw [← K.projection_value v, ← R.projection_value u, h]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  let D := logShift (k * (2 * (Real.pi : ℂ) * Complex.I)) (by simp)
  let L : C(logDomain, RootSpace M.family) := ⟨K.lift ∘ D, K.lift.continuous.comp D.continuous⟩
  have hp : rootProjection M.family ∘ L = logarithmicParameter M.radius M.radius_pos := by
    funext z
    exact (congrFun K.projection (D z)).trans
      (logarithmicParameter_int_shift M.radius M.radius_pos k z)
  have hD : D u = v := Subtype.ext hk.symm
  have hL : R.lift = L := M.continuous_lifts_unique R.lift L R.projection hp u (by
    change R.lift u = K.lift (D u)
    rw [hD, h])
  rw [hL]
  change Set.range (K.lift ∘ D) = Set.range K.lift
  exact D.surjective.range_comp K.lift

theorem rootMap_eq_lift (R : M.LogRoot) (t : unitPuncture) :
    R.rootMap ⟨t.val, mem_ball_zero_iff.mpr t.property.1⟩ =
      R.lift ⟨R.period * Complex.log t.val, R.scaled_log_mem t⟩ := by
  have h := M.preparation.coordinateChange.injective (R.parametrization_eq_lift t)
  exact Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun q : ℂ × ℂ => q.1) h))
    (congrArg (fun q : ℂ × ℂ => q.2) h))

theorem rootMap_zero (R : M.LogRoot) : R.rootMap ⟨0, mem_ball_self (by norm_num)⟩ = M.origin := by
  apply M.central_fibre
  apply Subtype.ext
  change (M.radius : ℂ) * 0 ^ R.period = 0
  rw [zero_pow (ne_of_gt R.period_pos), mul_zero]

theorem lift_mem_range_rootMap (R : M.LogRoot) (u : logDomain) : R.lift u ∈ Set.range R.rootMap := by
  obtain ⟨t, ht, he⟩ := M.fixed_root_hits R u (R.lift u) rfl (congrFun R.projection u)
  refine ⟨⟨t, ht⟩, ?_⟩
  have h := M.preparation.coordinateChange.injective he
  exact Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun q : ℂ × ℂ => q.1) h))
    (congrArg (fun q : ℂ × ℂ => q.2) h))

theorem range_rootMap (R : M.LogRoot) :
    Set.range R.rootMap = insert M.origin (Set.range R.lift) := by
  ext e
  constructor
  · rintro ⟨t, rfl⟩
    by_cases ht : t.val = 0
    · left
      have he : t = ⟨0, mem_ball_self (by norm_num)⟩ := Subtype.ext ht
      rw [he, R.rootMap_zero]
    · right
      exact ⟨⟨R.period * Complex.log t.val,
        R.scaled_log_mem ⟨t.val, mem_ball_zero_iff.mp t.property, ht⟩⟩,
        (R.rootMap_eq_lift ⟨t.val, mem_ball_zero_iff.mp t.property, ht⟩).symm⟩
  · rintro (rfl | ⟨u, rfl⟩)
    · exact ⟨⟨0, mem_ball_self (by norm_num)⟩, R.rootMap_zero⟩
    · exact R.lift_mem_range_rootMap u

theorem range_rootMap_eq_of_meet (R K : M.LogRoot) (e : RootSpace M.family)
    (he : e ≠ M.origin) (hR : e ∈ Set.range R.rootMap) (hK : e ∈ Set.range K.rootMap) :
    Set.range R.rootMap = Set.range K.rootMap := by
  rw [R.range_rootMap] at hR
  rw [K.range_rootMap] at hK
  obtain ⟨u, hu⟩ := (mem_insert_iff.mp hR).resolve_left he
  obtain ⟨v, hv⟩ := (mem_insert_iff.mp hK).resolve_left he
  rw [R.range_rootMap, K.range_rootMap, R.lift_range_eq_of_meet K u v (hu.trans hv.symm)]

end PreparedModel.LogRoot
end
end Ueda.Normalization
