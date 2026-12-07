module
public import UedaTypeLinearization.Normalization.ProperPowerDisc

/-! Each parametrizing disc maps properly to the prepared curve. A primitive
parametrization is a closed topological embedding, including at its center. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace Topology
open scoped Topology
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace PreparedModel.LogRoot
variable {s : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} {M : PreparedModel s Ω} (R : M.LogRoot)

def rootMap (t : baseDisc 1) : RootSpace M.family :=
  ⟨(powerDiscMap M.radius M.radius_pos R.period R.period_pos t, R.extension t.val),
    R.extension_equation t.val t.property⟩

theorem continuous_rootMap : Continuous R.rootMap := by
  have he : Continuous (fun t : baseDisc 1 => R.extension t.val) :=
    continuousOn_iff_continuous_restrict.mp R.extension_analytic.continuousOn
  exact ((continuous_powerDiscMap M.radius M.radius_pos R.period R.period_pos).prodMk he).subtype_mk _

theorem projection_rootMap : rootProjection M.family ∘ R.rootMap =
    powerDiscMap M.radius M.radius_pos R.period R.period_pos := rfl

theorem proper_rootMap : IsProperMap R.rootMap :=
  isProperMap_of_comp_of_t2 R.continuous_rootMap (continuous_rootProjection M.family)
    (proper_powerDiscMap M.radius M.radius_pos R.period R.period_pos)

theorem ambient_rootMap (t : baseDisc 1) :
    M.preparation.coordinateChange (rootPoint (R.rootMap t)) = R.parametrization t.val := rfl

theorem rootMap_injective (hp : R.IsPrimitive) : Function.Injective R.rootMap := by
  intro t u h
  apply Subtype.ext
  apply R.parametrization_injective hp t.property u.property
  exact congrArg (fun e : RootSpace M.family => M.preparation.coordinateChange (rootPoint e)) h

theorem rootMap_closedEmbedding (hp : R.IsPrimitive) : IsClosedEmbedding R.rootMap :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap R.continuous_rootMap
    (R.rootMap_injective hp) R.proper_rootMap.isClosedMap

theorem finite_rootMap_fibre (e : RootSpace M.family) : (R.rootMap ⁻¹' {e}).Finite := by
  apply (finite_powerDiscMap_fibre M.radius M.radius_pos R.period R.period_pos
    (rootProjection M.family e)).subset
  intro t ht
  exact congrArg (rootProjection M.family) (show R.rootMap t = e from ht)

end PreparedModel.LogRoot
end
end Ueda.Normalization
