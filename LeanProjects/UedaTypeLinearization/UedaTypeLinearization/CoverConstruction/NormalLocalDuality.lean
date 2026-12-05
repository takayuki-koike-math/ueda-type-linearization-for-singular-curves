module

public import UedaTypeLinearization.CoverConstruction.NormalModuleSheaf

/-! Natural dual bases and the intrinsic sheaf-Hom interpretation of the normal sheaf. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Conormal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option Elab.async false
variable {E X R : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {C : Set X} {W : R → Opens C}

namespace NaturalBasis
variable (B : NaturalBasis (E := E) C W)
  (D : ∀ p : C, PrincipalEquationAt (E := E) C p)

theorem coordinate_value (r : R) (U : Opens C) (hU : U ≤ W r)
    (s : Section (E := E) C U) (p : U) :
    ((B.equiv r U hU).symm s).val p =
      (B.pointEquiv D r ⟨p.val, hU p.property⟩).symm (s.val p) := by
  apply (B.pointEquiv D r ⟨p.val, hU p.property⟩).injective
  exact (B.equiv_value r U hU ((B.equiv r U hU).symm s) p).symm.trans
    ((congrArg (fun t : Section (E := E) C U => t.val p)
      ((B.equiv r U hU).apply_symm_apply s)).trans
        ((B.pointEquiv D r ⟨p.val, hU p.property⟩).apply_symm_apply (s.val p)).symm)

def dualGenerator (r : R) (U : Opens C) (hU : U ≤ W r) : NormalSection (E := E) C U where
  val p := (B.pointEquiv D r ⟨p.val, hU p.property⟩).symm.toLinearMap
  property V i s := by
    have he : (fun p : V =>
        (B.pointEquiv D r ⟨p.val, hU (i.le p.property)⟩).symm (s.val p)) =
        ((B.equiv r V (i.le.trans hU)).symm s).val :=
      funext (fun p => (B.coordinate_value D r V (i.le.trans hU) s p).symm)
    exact (congrArg (fun g : ∀ p : V, PointRing (E := E) C p.val =>
      (scalarLocal (E := E) C).pred g) he).mpr
        ((B.equiv r V (i.le.trans hU)).symm s).property

theorem dualGenerator_pair (r : R) (U : Opens C) (hU : U ≤ W r)
    (s : Section (E := E) C U) :
    normalPair C (B.dualGenerator D r U hU) s = (B.equiv r U hU).symm s := by
  apply Subtype.ext
  funext p
  exact (B.coordinate_value D r U hU s p).symm

def dualLinear (r : R) (U : Opens C) (hU : U ≤ W r) :
    ScalarSection (E := E) C U →ₗ[ScalarSection (E := E) C U] NormalSection (E := E) C U where
  toFun a := a • B.dualGenerator D r U hU
  map_add' a b := add_smul a b _
  map_smul' a b := mul_smul a b _

def dualCoordinate (r : R) (U : Opens C) (hU : U ≤ W r) :
    NormalSection (E := E) C U →ₗ[ScalarSection (E := E) C U] ScalarSection (E := E) C U where
  toFun f := normalPair C f (B.equiv r U hU 1)
  map_add' f g := rfl
  map_smul' a f := rfl

theorem dualCoordinate_dualLinear (r : R) (U : Opens C) (hU : U ≤ W r)
    (a : ScalarSection (E := E) C U) :
    B.dualCoordinate r U hU (B.dualLinear D r U hU a) = a := by
  apply Subtype.ext
  funext p
  change a.val p * ((B.pointEquiv D r ⟨p.val, hU p.property⟩).symm
    ((B.equiv r U hU 1).val p)) = a.val p
  rw [← B.coordinate_value D r U hU, LinearEquiv.symm_apply_apply]
  exact mul_one _

theorem dualLinear_dualCoordinate (r : R) (U : Opens C) (hU : U ≤ W r)
    (f : NormalSection (E := E) C U) :
    B.dualLinear D r U hU (B.dualCoordinate r U hU f) = f := by
  apply Subtype.ext
  funext p
  apply LinearMap.ext
  intro v
  obtain ⟨a, rfl⟩ := (B.pointEquiv D r ⟨p.val, hU p.property⟩).surjective v
  have hb : (B.equiv r U hU 1).val p = (B.generator r).val ⟨p.val, hU p.property⟩ := by
    simpa only [show (1 : ScalarSection (E := E) C U).val p = 1 from rfl, one_smul]
      using B.equiv_value r U hU 1 p
  change (f.val p ((B.equiv r U hU 1).val p)) *
      ((B.pointEquiv D r ⟨p.val, hU p.property⟩).symm
        (B.pointEquiv D r ⟨p.val, hU p.property⟩ a)) = _
  rw [LinearEquiv.symm_apply_apply, hb]
  change _ = f.val p (a • (B.generator r).val ⟨p.val, hU p.property⟩)
  rw [map_smul, smul_eq_mul, mul_comm]

def dualEquiv (r : R) (U : Opens C) (hU : U ≤ W r) :
    ScalarSection (E := E) C U ≃ₗ[ScalarSection (E := E) C U] NormalSection (E := E) C U :=
  { B.dualLinear D r U hU with
    invFun := B.dualCoordinate r U hU
    left_inv := B.dualCoordinate_dualLinear D r U hU
    right_inv := B.dualLinear_dualCoordinate D r U hU }

def normalBasis : Formal.LocalBasisData (scalarRingPresheaf (E := E) C)
    (normalModulePresheaf (E := E) C) W where
  equiv := B.dualEquiv D
  natural r U V hV i a := rfl

theorem normalBasis_generator (r : R) :
    (B.normalBasis D).equiv r (W r) le_rfl 1 = B.dualGenerator D r (W r) le_rfl := by
  change (1 : ScalarSection (E := E) C (W r)) • B.dualGenerator D r (W r) le_rfl = _
  exact one_smul _ _

end NaturalBasis
end
end Ueda.Conormal
