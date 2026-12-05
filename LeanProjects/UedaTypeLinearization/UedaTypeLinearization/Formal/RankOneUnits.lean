module

public import UedaTypeLinearization.ChoiceIndependentAssembly

/-! Units are exactly the linear automorphisms of a free rank-one
module. The comparison respects restriction along arbitrary ring maps. -/

@[expose] public section
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {R S : Type*} [CommRing R] [CommRing S]

theorem rankOne_apply (e : R ≃ₗ[R] R) (x : R) : e x = e 1 * x := by
  have h := e.map_smul x (1 : R)
  simpa only [smul_eq_mul, mul_one, mul_comm x (e 1)] using h

def rankOneUnit (e : R ≃ₗ[R] R) : Rˣ where
  val := e 1
  inv := e.symm 1
  val_inv := (rankOne_apply e (e.symm 1)).symm.trans (e.apply_symm_apply 1)
  inv_val := (rankOne_apply e.symm (e 1)).symm.trans (e.symm_apply_apply 1)

def unitLinearEquiv (u : Rˣ) : R ≃ₗ[R] R where
  toFun x := u.val * x
  invFun x := u.inv * x
  left_inv x := by
    change u.inv * (u.val * x) = x
    rw [← mul_assoc, u.inv_val, one_mul]
  right_inv x := by
    change u.val * (u.inv * x) = x
    rw [← mul_assoc, u.val_inv, one_mul]
  map_add' x y := mul_add _ _ _
  map_smul' a x := by change u.val * (a * x) = a * (u.val * x); ring

theorem unitLinearEquiv_apply (u : Rˣ) (x : R) : unitLinearEquiv u x = u.val * x := rfl

theorem rankOneUnit_unitLinearEquiv (u : Rˣ) : rankOneUnit (unitLinearEquiv u) = u := by
  apply Units.ext
  change u.val * 1 = u.val
  exact mul_one _

theorem unitLinearEquiv_rankOneUnit (e : R ≃ₗ[R] R) : unitLinearEquiv (rankOneUnit e) = e := by
  ext x
  exact (rankOne_apply e x).symm

def rankOneEquivalence : Rˣ ≃ (R ≃ₗ[R] R) where
  toFun := unitLinearEquiv
  invFun := rankOneUnit
  left_inv := rankOneUnit_unitLinearEquiv
  right_inv := unitLinearEquiv_rankOneUnit

theorem unitLinearEquiv_injective : Function.Injective (unitLinearEquiv (R := R)) :=
  rankOneEquivalence.injective

theorem unitLinearEquiv_mul (u v : Rˣ) :
    unitLinearEquiv (u * v) = (unitLinearEquiv u).trans (unitLinearEquiv v) := by
  ext x
  change (u.val * v.val) * x = v.val * (u.val * x)
  ring

/-- The restriction/base change of an automorphism of the rank-one free
module. It is determined by the image of its unit coefficient. -/
def restrictRankOne (f : R →+* S) (e : R ≃ₗ[R] R) : S ≃ₗ[S] S :=
  unitLinearEquiv (Units.map f.toMonoidHom (rankOneUnit e))

theorem restrictRankOne_naturality (f : R →+* S) (e : R ≃ₗ[R] R) (x : R) :
    f (e x) = restrictRankOne f e (f x) := by
  rw [rankOne_apply e x, map_mul]
  rfl

theorem restrictRankOne_unit (f : R →+* S) (u : Rˣ) :
    restrictRankOne f (unitLinearEquiv u) = unitLinearEquiv (Units.map f.toMonoidHom u) := by
  rw [restrictRankOne, rankOneUnit_unitLinearEquiv]

theorem restrictRankOne_comp {T : Type*} [CommRing T] (f : R →+* S) (g : S →+* T)
    (e : R ≃ₗ[R] R) : restrictRankOne g (restrictRankOne f e) = restrictRankOne (g.comp f) e := by
  simp only [restrictRankOne, rankOneUnit_unitLinearEquiv]
  rfl

end
end Ueda.Formal
