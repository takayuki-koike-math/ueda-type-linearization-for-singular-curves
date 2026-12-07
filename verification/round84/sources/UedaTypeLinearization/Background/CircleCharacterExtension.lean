module
public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Isomorphisms

/-! Divisibility and extension of U(1)-valued characters, derived from
the ordinary exponential map and Baer's criterion in mathlib. -/
@[expose] public section
namespace Ueda.Characters
noncomputable section
set_option backward.isDefEq.respectTransparency false

def circleExpAdd : ℝ →+ Additive Circle where
  toFun x := Additive.ofMul (Circle.exp x)
  map_zero' := Circle.exp_zero
  map_add' := Circle.exp_add

theorem circleExpAdd_surjective : Function.Surjective circleExpAdd :=
  Circle.exp_surjective

instance additiveCircle_divisible : DivisibleBy (Additive Circle) ℤ :=
  circleExpAdd_surjective.divisibleBy circleExpAdd (fun a n => map_zsmul circleExpAdd n a)

instance additiveCircle_injective : Module.Injective ℤ (Additive Circle) :=
  (Module.Baer.of_divisible (Additive Circle)).injective

theorem extend_from_kernel {M N A : Type} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup A] [Module.Injective ℤ A]
    (d : M →ₗ[ℤ] N) (f : M →ₗ[ℤ] A) (h : LinearMap.ker d ≤ LinearMap.ker f) :
    ∃ g : N →ₗ[ℤ] A, g.comp d = f := by
  let e := d.quotKerEquivRange
  let fQ := (LinearMap.ker d).liftQ f h
  let fR := fQ.comp e.symm.toLinearMap
  obtain ⟨g, hg⟩ := Module.Injective.out (LinearMap.range d).subtype
    Subtype.val_injective fR
  refine ⟨g, ?_⟩
  ext x
  have he : e.symm ⟨d x, ⟨x, rfl⟩⟩ = Submodule.Quotient.mk x := by
    apply e.injective
    rw [e.apply_symm_apply]
    rfl
  have hh := hg ⟨d x, ⟨x, rfl⟩⟩
  change g (d x) = fQ (e.symm ⟨d x, ⟨x, rfl⟩⟩) at hh
  rw [he] at hh
  exact hh

end
end Ueda.Characters
