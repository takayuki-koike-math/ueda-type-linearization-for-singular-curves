module

public import UedaTypeLinearization.Ordinary.BasisComparison

/-! The restricted Cartier bundle, specified by the reciprocal local-equation
transition rule, is the intrinsic normal sheaf. No flatness is required. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Conormal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option Elab.async false
variable {E X R : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {C : Set X} {W : R → Opens C}

namespace NaturalBasis
variable (B : NaturalBasis (E := E) C W)
  (D : ∀ p : C, PrincipalEquationAt (E := E) C p)

def changeUnit (r s : R) (U : Opens C) (hr : U ≤ W r) (hs : U ≤ W s) :
    (ScalarSection (E := E) C U)ˣ := Formal.frameChange (B.equiv r U hr) (B.equiv s U hs)

theorem normal_change_inverse (r s : R) (U : Opens C) (hr : U ≤ W r) (hs : U ≤ W s) :
    ((B.normalBasis D).equiv s U hs).symm ((B.normalBasis D).equiv r U hr 1) =
      (B.changeUnit r s U hr hs)⁻¹.val := by
  let a := B.changeUnit r s U hr hs
  let b : ScalarSection (E := E) C U :=
    ((B.normalBasis D).equiv s U hs).symm ((B.normalBasis D).equiv r U hr 1)
  have he : B.dualEquiv D s U hs b = B.dualEquiv D r U hr 1 :=
    ((B.normalBasis D).equiv s U hs).apply_symm_apply _
  have hb : b * a.val = 1 := by
    have hp := B.normalPair_dualEquiv D s U hs b (B.equiv r U hr 1)
    rw [he] at hp
    have hp' := B.normalPair_dualEquiv D r U hr 1 (B.equiv r U hr 1)
    have hz : scalarSectionProduct U (1 : ScalarSection (E := E) C U)
        ((B.equiv r U hr).symm (B.equiv r U hr 1)) = 1 := by
      rw [LinearEquiv.symm_apply_apply]
      exact one_mul _
    exact hp.symm.trans (hp'.trans hz)
  change b = a⁻¹.val
  calc
    b = b * (a.val * a.inv) := by rw [a.val_inv, mul_one]
    _ = a.inv := by rw [← mul_assoc, hb, one_mul]

end NaturalBasis

variable (D : ∀ p : C, DefiningEquationAt (E := E) C p) (hthin : interior C = ∅)

/-- An O_C-module with the ordinary local frames 1/f_p of O_X(C)|_C.
Its transition is the inverse of the restricted ideal transition.
The equations, cover and quotient ring are actual holomorphic germ objects.
See ANNS III.2.65, formula (165); reciprocal frames give this convention. -/
structure RestrictedCartierPresentation
    (M : SheafOfModules.{0} (scalarRingSheaf (E := E) C)) where
  basis : Ordinary.Basis M (equationCover D)
  change : ∀ r s U (hr : U ≤ equationCover D r) (hs : U ≤ equationCover D s),
    (basis.equiv s U hs).symm (basis.equiv r U hr 1) =
      ((equationNaturalBasis D hthin).changeUnit r s U hr hs)⁻¹.val

def normalCartierPresentation :
    RestrictedCartierPresentation D hthin (normalModuleSheaf (E := E) C) where
  basis := (equationNaturalBasis D hthin).normalBasis (fun p => (D p).toPrincipal)
  change := (equationNaturalBasis D hthin).normal_change_inverse (fun p => (D p).toPrincipal)

namespace RestrictedCartierPresentation
variable {D hthin} {M : SheafOfModules.{0} (scalarRingSheaf (E := E) C)}
  (A : RestrictedCartierPresentation D hthin M)

theorem same_normal_transitions : Ordinary.SameTransitions A.basis
    (normalCartierPresentation D hthin).basis := fun r s U hr hs =>
  (A.change r s U hr hs).trans ((normalCartierPresentation D hthin).change r s U hr hs).symm

def normalIso : M ≅ normalModuleSheaf (E := E) C :=
  Ordinary.Basis.comparisonIso A.basis (normalCartierPresentation D hthin).basis
    A.same_normal_transitions (equationCover_covers D)

theorem normalIso_frame (r : C) (U : Opens C) (hU : U ≤ equationCover D r)
    (a : ScalarSection (E := E) C U) :
    A.normalIso.hom.val.app (op U) (A.basis.equiv r U hU a) =
      (equationNaturalBasis D hthin).dualEquiv (fun p => (D p).toPrincipal) r U hU a :=
  Ordinary.Basis.comparisonIso_frame A.basis (normalCartierPresentation D hthin).basis
    A.same_normal_transitions (equationCover_covers D) r U hU a

theorem reciprocal_frame_pairing (r : C) (U : Opens C) (hU : U ≤ equationCover D r) :
    normalPair C (A.normalIso.hom.val.app (op U) (A.basis.equiv r U hU 1))
      ((equationNaturalBasis D hthin).equiv r U hU 1) = 1 := by
  rw [A.normalIso_frame]
  exact ((equationNaturalBasis D hthin).normalPair_dualEquiv
    (fun p => (D p).toPrincipal) r U hU 1 _).trans (by
      rw [LinearEquiv.symm_apply_apply]
      exact one_mul _)

def uniqueIso {N : SheafOfModules.{0} (scalarRingSheaf (E := E) C)}
    (A' : RestrictedCartierPresentation D hthin N) : M ≅ N :=
  A.normalIso ≪≫ A'.normalIso.symm

end RestrictedCartierPresentation
end
end Ueda.Conormal
