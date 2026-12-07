module
public import UedaTypeLinearization.Normalization.PrimitiveInjectivity

/-! Finite, injective parametrizations of the reduced prepared curve. -/
@[expose] public section
open Set Metric Polynomial TopologicalSpace
open scoped Topology
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace PreparedModel
variable {s : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} (M : PreparedModel s Ω)

def primitiveBranch (j : M.BranchIndex) : M.LogRoot := (M.branch j).primitive

theorem primitiveBranch_injective (j : M.BranchIndex) :
    Set.InjOn (M.primitiveBranch j).parametrization (ball 0 1) :=
  (M.primitiveBranch j).parametrization_injective (M.branch j).primitive_isPrimitive

theorem finite_primitive_discs_cover (e : RootSpace M.family) :
    ∃ (j : M.BranchIndex) (t : ℂ), t ∈ ball 0 1 ∧
      (M.primitiveBranch j).parametrization t = M.preparation.coordinateChange (rootPoint e) := by
  by_cases hx : e.val.1.val = 0
  · have he : e = M.origin := M.central_fibre e (Subtype.ext hx)
    let j : M.BranchIndex := Classical.choice inferInstance
    refine ⟨j, 0, mem_ball_self (by norm_num), ?_⟩
    rw [(M.primitiveBranch j).parametrization_zero, he]
    exact (map_zero M.preparation.coordinateChange).symm
  · obtain ⟨u, hu⟩ := logarithmicParameter_surjective M.radius M.radius_pos e.val.1 hx
    obtain ⟨R, hR⟩ := M.exists_logRoot_at u e hu.symm
    let j : M.BranchIndex := ⟨R.lift logBasepoint, congrFun R.projection logBasepoint⟩
    have hj : (M.primitiveBranch j).lift u = e := by
      change (M.branch j).lift u = e
      rw [M.branch_lift R, hR]
    obtain ⟨t, ht, he⟩ := M.fixed_root_hits (M.primitiveBranch j) u e hj hu.symm
    exact ⟨j, t, ht, he⟩

end PreparedModel
end
end Ueda.Normalization
