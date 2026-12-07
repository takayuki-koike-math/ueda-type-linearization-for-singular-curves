module
public import UedaTypeLinearization.Normalization.LogarithmicDisc

/-! Bounded holomorphic roots on the logarithmic half-plane, with a proved
finite imaginary period. All of these data are constructed from preparation. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace
open scoped Topology
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Extension
namespace PreparedModel
variable {s : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} (M : PreparedModel s Ω)

structure LogRoot where
  lift : C(logDomain, RootSpace M.family)
  projection : rootProjection M.family ∘ lift = logarithmicParameter M.radius M.radius_pos
  period : ℕ
  period_pos : 0 < period
  periodic : ∀ z, lift (logDeckShift^[period] z) = lift z

theorem exists_logRoot_at (a : logDomain) (e : RootSpace M.family)
    (he : rootProjection M.family e = logarithmicParameter M.radius M.radius_pos a) :
    ∃ R : M.LogRoot, R.lift a = e := by
  obtain ⟨L, ⟨hLe, hL⟩, _⟩ := M.exists_continuous_root_lift
    (logarithmicParameter M.radius M.radius_pos)
    (logarithmicParameter_ne_zero M.radius M.radius_pos) a e he
  obtain ⟨k, hk, hper⟩ := periodic_lift_on_of_finite_fibre
    (rootProjection M.family) {x | x.val ≠ 0} M.punctured_covering
    (logarithmicParameter M.radius M.radius_pos) L L.continuous hL
    (logarithmicParameter_ne_zero M.radius M.radius_pos) logDeckShift
    (logarithmicParameter_shift M.radius M.radius_pos) a
    (M.finite_fibres _)
  exact ⟨⟨L, hL, k, hk, hper⟩, hLe⟩

theorem exists_logRoot (e : RootSpace M.family)
    (he : rootProjection M.family e = logarithmicParameter M.radius M.radius_pos logBasepoint) :
    ∃ R : M.LogRoot, R.lift logBasepoint = e := M.exists_logRoot_at logBasepoint e he

theorem logRoot_nonempty : Nonempty M.LogRoot := by
  obtain ⟨e, he⟩ := M.projection_surjective
    (logarithmicParameter M.radius M.radius_pos logBasepoint)
  obtain ⟨R, _⟩ := M.exists_logRoot e he
  exact ⟨R⟩

namespace LogRoot
variable {M} (R : M.LogRoot)

def function : ℂ → ℂ := M.liftFunction R.lift

theorem projection_value (z : logDomain) :
    (rootProjection M.family (R.lift z)).val = (M.radius : ℂ) * Complex.exp z.val :=
  congrArg Subtype.val (congrFun R.projection z)

theorem analytic : AnalyticOnNhd ℂ R.function logDomain := by
  apply M.liftFunction_analytic logDomain.isOpen (fun z => (M.radius : ℂ) * Complex.exp z)
  · intro z _
    exact analyticAt_const.mul
      (Complex.differentiable_exp.differentiableOn.analyticAt
        (isOpen_univ.mem_nhds (mem_univ z)))
  · intro z hz
    exact logarithmicParameter_ne_zero M.radius M.radius_pos ⟨z, hz⟩
  · exact R.projection_value

theorem bound (z : logDomain) : ‖R.function z.val‖ < M.preparation.fiberRadius / 2 :=
  M.liftFunction_bound R.lift z

theorem equation (z : logDomain) :
    (coefficientPolynomial M.preparation.coefficient (M.preparation.degree + 1)
      ((M.radius : ℂ) * Complex.exp z.val)).eval (R.function z.val) = 0 := by
  have h := (R.lift z).property
  change (coefficientPolynomial M.preparation.coefficient (M.preparation.degree + 1)
    (rootProjection M.family (R.lift z)).val).eval (R.lift z).val.2 = 0 at h
  rw [R.projection_value] at h
  change (coefficientPolynomial M.preparation.coefficient (M.preparation.degree + 1)
    ((M.radius : ℂ) * Complex.exp z.val)).eval (M.liftFunction R.lift z.val) = 0
  exact (M.liftFunction_apply R.lift z).symm ▸ h

theorem periodic_value (z : logDomain) :
    R.function (z.val + R.period * (2 * (Real.pi : ℂ) * Complex.I)) = R.function z.val := by
  have hi := logShift_iterate (2 * (Real.pi : ℂ) * Complex.I) (by simp) R.period z
  change (logDeckShift^[R.period] z).val = _ at hi
  rw [← hi]
  change M.liftFunction R.lift (logDeckShift^[R.period] z).val = M.liftFunction R.lift z.val
  rw [M.liftFunction_apply, M.liftFunction_apply]
  exact congrArg (fun w : RootSpace M.family => w.val.2) (R.periodic z)

end LogRoot
end PreparedModel
end
end Ueda.Normalization
