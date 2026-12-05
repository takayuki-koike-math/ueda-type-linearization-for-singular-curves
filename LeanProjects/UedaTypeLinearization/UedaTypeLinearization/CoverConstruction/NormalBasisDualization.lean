module

public import UedaTypeLinearization.ConormalReflexiveAssembly

/-! Dualizing any natural basis of the normal sheaf via the proved intrinsic biduality. -/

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
  {C : Set X}

def Biduality (C : Set X) : Prop :=
  ∀ U : Opens C, Function.Bijective (conormalToFunctional (E := E) (C := C) (U := U))

theorem pairing_ext (hdual : Biduality (E := E) C) {U : Opens C} {s t : Section (E := E) C U}
    (h : ∀ (V : Opens C) (hV : V ≤ U) (f : NormalSection (E := E) C V),
      normalPair C f (sectionRestriction C (homOfLE hV) s) =
        normalPair C f (sectionRestriction C (homOfLE hV) t)) : s = t := by
  apply (hdual U).injective
  apply LocalNormalFunctional.ext
  exact h

theorem pair_add_right {U : Opens C} (f : NormalSection (E := E) C U) (s t : Section (E := E) C U) :
    normalPair C f (s + t) = normalPair C f s + normalPair C f t := (normalPairLinear C f).map_add s t

theorem pair_smul_right {U : Opens C} (f : NormalSection (E := E) C U)
    (a : ScalarSection (E := E) C U) (s : Section (E := E) C U) :
    normalPair C f (a • s) = a * normalPair C f s := (normalPairLinear C f).map_smul a s

abbrev NormalNaturalBasis (C : Set X) (W : R → Opens C) :=
  Formal.LocalBasisData (scalarRingPresheaf (E := E) C) (normalModulePresheaf (E := E) C) W

namespace NormalNaturalBasis
variable {W : R → Opens C} (G : NormalNaturalBasis (E := E) C W)

def coordinates (r : R) (U : Opens C) (hU : U ≤ W r) :
    NormalSection (E := E) C U ≃ₗ[ScalarSection (E := E) C U] ScalarSection (E := E) C U :=
  (G.equiv r U hU).symm

theorem coordinates_natural (r : R) {U V : Opens C} (hV : V ≤ W r) (i : U ⟶ V)
    (f : NormalSection (E := E) C V) :
    scalarRestriction C i (G.coordinates r V hV f) =
      G.coordinates r U (i.le.trans hV) (normalRestriction C i f) := by
  apply (G.equiv r U (i.le.trans hV)).injective
  exact (G.natural r hV i _).symm.trans
    ((congrArg (normalRestriction C i) ((G.equiv r V hV).apply_symm_apply f)).trans
      ((G.equiv r U (i.le.trans hV)).apply_symm_apply _).symm)

def basisFunctional (r : R) (U : Opens C) (hU : U ≤ W r) (a : ScalarSection (E := E) C U) :
    LocalNormalFunctional (E := E) C U where
  app V hV := (LinearMap.mulLeft (ScalarSection (E := E) C V) (scalarRestriction C (homOfLE hV) a)).comp
    (G.coordinates r V (hV.trans hU)).toLinearMap
  natural V Z hZ i f := by
    exact ((scalarRestriction C i).map_mul (scalarRestriction C (homOfLE hZ) a)
      (G.coordinates r Z (hZ.trans hU) f)).trans
      (congrArg (scalarRestriction C (homOfLE (i.le.trans hZ)) a * ·)
        (G.coordinates_natural r (hZ.trans hU) i f))

variable (hdual : Biduality (E := E) C)

def dualSection (r : R) (U : Opens C) (hU : U ≤ W r) (a : ScalarSection (E := E) C U) :
    Section (E := E) C U :=
  (Equiv.ofBijective _ (hdual U)).symm (G.basisFunctional r U hU a)

theorem dualSection_spec (r : R) (U : Opens C) (hU : U ≤ W r) (a : ScalarSection (E := E) C U)
    (V : Opens C) (hV : V ≤ U) (f : NormalSection (E := E) C V) :
    normalPair C f (sectionRestriction C (homOfLE hV) (G.dualSection hdual r U hU a)) =
      scalarRestriction C (homOfLE hV) a * G.coordinates r V (hV.trans hU) f :=
  congrArg (fun F : LocalNormalFunctional (E := E) C U => F.app V hV f)
    ((Equiv.ofBijective _ (hdual U)).apply_symm_apply (G.basisFunctional r U hU a))

def dualLinear (r : R) (U : Opens C) (hU : U ≤ W r) :
    ScalarSection (E := E) C U →ₗ[ScalarSection (E := E) C U] Section (E := E) C U where
  toFun := G.dualSection hdual r U hU
  map_add' a b := by
    apply pairing_ext hdual
    intro V hV f
    rw [map_add, pair_add_right, G.dualSection_spec, G.dualSection_spec, G.dualSection_spec,
      map_add, add_mul]
  map_smul' a b := by
    apply pairing_ext hdual
    intro V hV f
    let i : V ⟶ U := homOfLE hV
    have hr : normalPair C f (sectionRestriction C i (a • G.dualSection hdual r U hU b)) =
        scalarRestriction C i a * (scalarRestriction C i b * G.coordinates r V (hV.trans hU) f) :=
      (congrArg (normalPair C f) ((sectionRestriction C i).map_smul' a _)).trans
        ((pair_smul_right f _ _).trans
          (congrArg (scalarRestriction C i a * ·) (G.dualSection_spec hdual r U hU b V hV f)))
    exact (G.dualSection_spec hdual r U hU (a * b) V hV f).trans
      ((congrArg (· * G.coordinates r V (hV.trans hU) f) (map_mul (scalarRestriction C i) a b)).trans
        ((mul_assoc _ _ _).trans hr.symm))

def dualCoefficient (r : R) (U : Opens C) (hU : U ≤ W r) (s : Section (E := E) C U) :
    ScalarSection (E := E) C U := normalPair C (G.equiv r U hU 1) s

theorem dualCoefficient_dualSection (r : R) (U : Opens C) (hU : U ≤ W r)
    (a : ScalarSection (E := E) C U) :
    G.dualCoefficient r U hU (G.dualSection hdual r U hU a) = a := by
  have h := G.dualSection_spec hdual r U hU a U le_rfl (G.equiv r U hU 1)
  have hcoord : G.coordinates r U hU (G.equiv r U hU 1) = 1 :=
    (G.equiv r U hU).symm_apply_apply 1
  exact h.trans ((congrArg (a * ·) hcoord).trans (mul_one _))

theorem functional_formula (r : R) (U : Opens C) (hU : U ≤ W r)
    (F : LocalNormalFunctional (E := E) C U) (V : Opens C) (hV : V ≤ U)
    (f : NormalSection (E := E) C V) :
    F.app V hV f = G.coordinates r V (hV.trans hU) f *
      scalarRestriction C (homOfLE hV) (F.app U le_rfl (G.equiv r U hU 1)) := by
  let a := G.coordinates r V (hV.trans hU) f
  have hs : f = a • G.equiv r V (hV.trans hU) 1 := by
    have hm : G.equiv r V (hV.trans hU) a = a • G.equiv r V (hV.trans hU) 1 := by
      simpa only [smul_eq_mul, mul_one] using (G.equiv r V (hV.trans hU)).map_smul a 1
    exact ((G.equiv r V (hV.trans hU)).apply_symm_apply f).symm.trans hm
  have hb : normalRestriction C (homOfLE hV) (G.equiv r U hU 1) =
      G.equiv r V (hV.trans hU) 1 :=
    (G.natural r hU (homOfLE hV) 1).trans
      (congrArg (G.equiv r V (hV.trans hU)) (map_one (scalarRestriction C (homOfLE hV))))
  have hn := (F.natural V U le_rfl (homOfLE hV) (G.equiv r U hU 1)).trans
    (congrArg (F.app V hV) hb)
  exact (congrArg (F.app V hV) hs).trans
    (((F.app V hV).map_smul a _).trans (congrArg (a * ·) hn.symm))

theorem dualSection_dualCoefficient (r : R) (U : Opens C) (hU : U ≤ W r)
    (s : Section (E := E) C U) :
    G.dualSection hdual r U hU (G.dualCoefficient r U hU s) = s := by
  apply pairing_ext hdual
  intro V hV f
  exact (G.dualSection_spec hdual r U hU _ V hV f).trans
    ((mul_comm _ _).trans (G.functional_formula r U hU (conormalToFunctional s) V hV f).symm)

def dualEquiv (r : R) (U : Opens C) (hU : U ≤ W r) :
    ScalarSection (E := E) C U ≃ₗ[ScalarSection (E := E) C U] Section (E := E) C U :=
  { G.dualLinear hdual r U hU with
    invFun := G.dualCoefficient r U hU
    left_inv := G.dualCoefficient_dualSection hdual r U hU
    right_inv := G.dualSection_dualCoefficient hdual r U hU }

theorem dualSection_restrict (r : R) {U V : Opens C} (hV : V ≤ W r) (i : U ⟶ V)
    (a : ScalarSection (E := E) C V) :
    sectionRestriction C i (G.dualSection hdual r V hV a) =
      G.dualSection hdual r U (i.le.trans hV) (scalarRestriction C i a) := by
  apply pairing_ext hdual
  intro Z hZ f
  exact (G.dualSection_spec hdual r V hV a Z (hZ.trans i.le) f).trans
    (G.dualSection_spec hdual r U (i.le.trans hV) (scalarRestriction C i a) Z hZ f).symm

def conormalBasis : NaturalBasis (E := E) C W where
  equiv := G.dualEquiv hdual
  natural r U V hV i a := G.dualSection_restrict hdual r hV i a

end NormalNaturalBasis
end
end Ueda.Conormal
