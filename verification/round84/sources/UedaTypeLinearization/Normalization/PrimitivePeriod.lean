module
public import UedaTypeLinearization.Normalization.FiniteParametrizations
public import Mathlib.Dynamics.PeriodicPts.Defs

/-! The least positive deck period is constructed from the finite covering.
Equality at a single point is promoted to equality of lifts before taking the
least period; this prevents replacing analytic branch separation by an input. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace
open scoped Topology
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false

def shiftOperation {E : Type} (L : logDomain → E) : logDomain → E := L ∘ logDeckShift

theorem shiftOperation_iterate {E : Type} (L : logDomain → E) (n : ℕ) (z : logDomain) :
    (shiftOperation^[n] L) z = L (logDeckShift^[n] z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (shiftOperation^[n] L) (logDeckShift z) = _
    rw [ih, Function.iterate_succ_apply]

namespace PreparedModel
variable {s : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} (M : PreparedModel s Ω)

theorem continuous_lifts_unique (L K : C(logDomain, RootSpace M.family))
    (hL : rootProjection M.family ∘ L = logarithmicParameter M.radius M.radius_pos)
    (hK : rootProjection M.family ∘ K = logarithmicParameter M.radius M.radius_pos)
    (a : logDomain) (h : L a = K a) : L = K := by
  obtain ⟨F, _, hu⟩ := M.exists_continuous_root_lift
    (logarithmicParameter M.radius M.radius_pos)
    (logarithmicParameter_ne_zero M.radius M.radius_pos)
    a (K a) (congrFun hK a)
  exact (hu L ⟨h, hL⟩).trans (hu K ⟨rfl, hK⟩).symm

namespace LogRoot
variable {M} (R : M.LogRoot)

theorem isPeriodicPt_shift : Function.IsPeriodicPt shiftOperation R.period (R.lift : logDomain → _) := by
  funext z
  rw [shiftOperation_iterate]
  exact R.periodic z

def primitive : M.LogRoot where
  lift := R.lift
  projection := R.projection
  period := Function.minimalPeriod shiftOperation (R.lift : logDomain → _)
  period_pos := R.isPeriodicPt_shift.minimalPeriod_pos R.period_pos
  periodic z := by
    have h := congrFun (Function.iterate_minimalPeriod
      (f := shiftOperation) (x := (R.lift : logDomain → _))) z
    rwa [shiftOperation_iterate] at h

def IsPrimitive : Prop :=
  R.period = Function.minimalPeriod shiftOperation (R.lift : logDomain → _)

theorem primitive_isPrimitive : R.primitive.IsPrimitive := rfl

theorem minimalPeriod_dvd_of_lift_iterate_eq (a : logDomain) (n : ℕ)
    (h : R.lift (logDeckShift^[n] a) = R.lift a) :
    Function.minimalPeriod shiftOperation (R.lift : logDomain → _) ∣ n := by
  let L : C(logDomain, RootSpace M.family) :=
    ⟨R.lift ∘ logDeckShift^[n], R.lift.continuous.comp (logDeckShift.continuous.iterate n)⟩
  have hinv (k : ℕ) (z : logDomain) :
      logarithmicParameter M.radius M.radius_pos (logDeckShift^[k] z) =
        logarithmicParameter M.radius M.radius_pos z := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', logarithmicParameter_shift, ih]
  have hp : rootProjection M.family ∘ L = logarithmicParameter M.radius M.radius_pos := by
    funext z
    exact (congrFun R.projection (logDeckShift^[n] z)).trans (hinv n z)
  have he := M.continuous_lifts_unique L R.lift hp R.projection a h
  have hper : Function.IsPeriodicPt shiftOperation n (R.lift : logDomain → _) := by
    funext z
    rw [shiftOperation_iterate]
    exact congrArg (fun F : C(logDomain, RootSpace M.family) => F z) he
  exact hper.minimalPeriod_dvd

end LogRoot
end PreparedModel
end
end Ueda.Normalization
