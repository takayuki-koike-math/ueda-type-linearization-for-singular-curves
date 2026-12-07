module
public import UedaTypeLinearization.CoverConstruction.ConnectedPreparedZero
public import Mathlib.Topology.Covering.Basic

/-! Actual finite proper projections of bounded polynomial zero loci.
These are constructed maps, not an additional normalization hypothesis. -/
@[expose] public section
open Set Metric Polynomial TopologicalSpace
namespace Ueda.Normalization
noncomputable section
variable {B : Type} [TopologicalSpace B]

def RootSpace (p : B → ℂ[X]) := {z : B × ℂ // (p z.1).eval z.2 = 0}

instance (p : B → ℂ[X]) : TopologicalSpace (RootSpace p) := inferInstanceAs
  (TopologicalSpace {z : B × ℂ // (p z.1).eval z.2 = 0})

instance [T2Space B] (p : B → ℂ[X]) : T2Space (RootSpace p) := inferInstanceAs
  (T2Space {z : B × ℂ // (p z.1).eval z.2 = 0})

def rootProjection (p : B → ℂ[X]) : RootSpace p → B := fun z => z.val.1

theorem continuous_rootProjection (p : B → ℂ[X]) : Continuous (rootProjection p) :=
  continuous_fst.comp continuous_subtype_val

def rootFibreEquiv (p : B → ℂ[X]) (x : B) :
    (rootProjection p ⁻¹' {x}) ≃ {y : ℂ // (p x).eval y = 0} where
  toFun z := ⟨z.val.val.2, by
    have hx : z.val.val.1 = x := z.property
    simpa only [← hx] using z.val.property⟩
  invFun y := ⟨⟨(x, y.val), y.property⟩, rfl⟩
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (show z.val.val.1 = x from z.property).symm rfl
  right_inv y := rfl

theorem finite_root_fibre (p : B → ℂ[X]) (x : B) (hp : p x ≠ 0) :
    (rootProjection p ⁻¹' {x}).Finite := by
  have hroots : {y : ℂ | (p x).eval y = 0}.Finite := by
    simpa only [Polynomial.IsRoot] using Polynomial.finite_setOf_isRoot hp
  letI := hroots.fintype
  letI : Finite (rootProjection p ⁻¹' {x}) := (rootFibreEquiv p x).finite_iff.mpr inferInstance
  exact Set.toFinite _

theorem rootProjection_surjective (p : B → ℂ[X])
    (hp : ∀ x, 0 < (p x).natDegree) : Function.Surjective (rootProjection p) := by
  intro x
  obtain ⟨y, hy⟩ := Complex.exists_root (Polynomial.natDegree_pos_iff_degree_pos.mp (hp x))
  exact ⟨⟨(x, y), hy⟩, rfl⟩

theorem rootProjection_closed (p : B → ℂ[X])
    (hc : Continuous (fun z : B × ℂ => (p z.1).eval z.2))
    (b : ℝ) (hbound : ∀ x y, (p x).eval y = 0 → ‖y‖ ≤ b) :
    IsClosedMap (rootProjection p) := by
  apply Ueda.Cover.closedMap_bounded_zero_projection
    {z : B × ℂ | (p z.1).eval z.2 = 0} (isClosed_eq hc continuous_const)
    (closedBall (0 : ℂ) b) (isCompact_closedBall _ _)
  intro z hz
  exact mem_closedBall_zero_iff.mpr (hbound z.1 z.2 hz)

theorem rootProjection_proper (p : B → ℂ[X])
    (hc : Continuous (fun z : B × ℂ => (p z.1).eval z.2))
    (hp : ∀ x, p x ≠ 0) (b : ℝ)
    (hbound : ∀ x y, (p x).eval y = 0 → ‖y‖ ≤ b) :
    IsProperMap (rootProjection p) := by
  exact isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨continuous_rootProjection p, rootProjection_closed p hc b hbound,
      fun x => (finite_root_fibre p x (hp x)).isCompact⟩

end
end Ueda.Normalization
