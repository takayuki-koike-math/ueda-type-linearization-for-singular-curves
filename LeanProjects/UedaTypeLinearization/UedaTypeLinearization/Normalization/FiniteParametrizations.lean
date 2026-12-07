module
public import UedaTypeLinearization.Normalization.ParametrizationCoverage

/-! A finite family of convergent parametrizations covers the entire prepared
curve. The index set is an actual finite regular fibre, not an extra hypothesis.
The family may contain repeated branches; primitivity is a separate issue. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace
open scoped Topology
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Extension
namespace PreparedModel
variable {s : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} (M : PreparedModel s Ω)

def BranchIndex := rootProjection M.family ⁻¹'
  {logarithmicParameter M.radius M.radius_pos logBasepoint}

instance : Fintype M.BranchIndex := M.finite_fibres _ |>.fintype

instance : Nonempty M.BranchIndex := by
  obtain ⟨e, he⟩ := M.projection_surjective
    (logarithmicParameter M.radius M.radius_pos logBasepoint)
  exact ⟨⟨e, he⟩⟩

def branch (j : M.BranchIndex) : M.LogRoot :=
  Classical.choose (M.exists_logRoot j.val j.property)

theorem branch_anchor (j : M.BranchIndex) : (M.branch j).lift logBasepoint = j.val :=
  Classical.choose_spec (M.exists_logRoot j.val j.property)

theorem lift_unique (R S : M.LogRoot) (h : R.lift logBasepoint = S.lift logBasepoint) :
    R.lift = S.lift := by
  obtain ⟨L, _, hu⟩ := M.exists_continuous_root_lift
    (logarithmicParameter M.radius M.radius_pos)
    (logarithmicParameter_ne_zero M.radius M.radius_pos)
    logBasepoint (S.lift logBasepoint) (congrFun S.projection logBasepoint)
  exact (hu R.lift ⟨h, R.projection⟩).trans (hu S.lift ⟨rfl, S.projection⟩).symm

theorem branch_lift (R : M.LogRoot) :
    (M.branch ⟨R.lift logBasepoint, congrFun R.projection logBasepoint⟩).lift = R.lift :=
  M.lift_unique _ _ (M.branch_anchor _)

theorem finite_discs_cover (e : RootSpace M.family) :
    ∃ (j : M.BranchIndex) (t : ℂ), t ∈ ball 0 1 ∧
      (M.branch j).parametrization t = M.preparation.coordinateChange (rootPoint e) := by
  by_cases hx : e.val.1.val = 0
  · have he : e = M.origin := M.central_fibre e (Subtype.ext hx)
    let j : M.BranchIndex := Classical.choice inferInstance
    refine ⟨j, 0, mem_ball_self (by norm_num), ?_⟩
    rw [(M.branch j).parametrization_zero, he]
    exact (map_zero M.preparation.coordinateChange).symm
  · obtain ⟨u, hu⟩ := logarithmicParameter_surjective M.radius M.radius_pos e.val.1 hx
    obtain ⟨R, hR⟩ := M.exists_logRoot_at u e hu.symm
    let j : M.BranchIndex := ⟨R.lift logBasepoint, congrFun R.projection logBasepoint⟩
    have hj : (M.branch j).lift u = e := by rw [M.branch_lift R, hR]
    obtain ⟨t, ht, he⟩ := M.fixed_root_hits (M.branch j) u e hj hu.symm
    exact ⟨j, t, ht, he⟩

end PreparedModel
end
end Ueda.Normalization
