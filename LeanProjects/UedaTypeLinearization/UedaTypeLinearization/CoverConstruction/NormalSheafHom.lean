module

public import UedaTypeLinearization.CoverConstruction.NormalLocalDuality

/-! The normal sheaf represents the sheaf Hom from I/I² to O_C. -/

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

namespace LocalConormalFunctional

@[ext] theorem ext {U : Opens C} {f g : LocalConormalFunctional (E := E) C U}
    (h : ∀ V hV s, f.app V hV s = g.app V hV s) : f = g := by
  cases f with
  | mk fa fn =>
    cases g with
    | mk ga gn =>
      have he : fa = ga := by
        funext V hV
        apply LinearMap.ext
        exact h V hV
      cases he
      rfl

def restrict {U V : Opens C} (F : LocalConormalFunctional (E := E) C V) (i : U ⟶ V) :
    LocalConormalFunctional (E := E) C U where
  app W hW := F.app W (hW.trans i.le)
  natural W T hT j s := F.natural W T (hT.trans i.le) j s

theorem restrict_comp {U V W : Opens C} (F : LocalConormalFunctional (E := E) C W)
    (i : U ⟶ V) (j : V ⟶ W) : (F.restrict j).restrict i = F.restrict (i ≫ j) := rfl

end LocalConormalFunctional

theorem normalToFunctional_restrict {U V : Opens C} (f : NormalSection (E := E) C V)
    (i : U ⟶ V) :
    normalToFunctional C (normalRestriction C i f) = (normalToFunctional C f).restrict i := rfl

namespace NaturalBasis
variable {W : R → Opens C} (B : NaturalBasis (E := E) C W)
  (D : ∀ p : C, PrincipalEquationAt (E := E) C p)

def scalarSectionProduct (U : Opens C) (a b : ScalarSection (E := E) C U) :
    ScalarSection (E := E) C U := a * b

theorem normalPair_dualEquiv (r : R) (U : Opens C) (hU : U ≤ W r)
    (a : ScalarSection (E := E) C U) (s : Section (E := E) C U) :
    normalPair C (B.dualEquiv D r U hU a) s =
      scalarSectionProduct U a ((B.equiv r U hU).symm s) := by
  apply Subtype.ext
  funext p
  exact congrArg (a.val p * ·) (B.coordinate_value D r U hU s p).symm

theorem functional_local_formula (r : R) (U : Opens C) (hU : U ≤ W r)
    (F : LocalConormalFunctional (E := E) C U) (V : Opens C) (hV : V ≤ U)
    (s : Section (E := E) C V) :
    F.app V hV s = scalarSectionProduct V ((B.equiv r V (hV.trans hU)).symm s)
      (scalarRestriction C (homOfLE hV) (F.app U le_rfl (B.equiv r U hU 1))) := by
  let a : ScalarSection (E := E) C V := (B.equiv r V (hV.trans hU)).symm s
  have hs : s = a • B.equiv r V (hV.trans hU) 1 := by
    exact ((B.equiv r V (hV.trans hU)).apply_symm_apply s).symm.trans
      (by simpa only [smul_eq_mul, mul_one] using (B.equiv r V (hV.trans hU)).map_smul a 1)
  have hb : sectionRestriction C (homOfLE hV) (B.equiv r U hU 1) =
      B.equiv r V (hV.trans hU) 1 :=
    (B.natural r hU (homOfLE hV) 1).trans
      (congrArg (B.equiv r V (hV.trans hU)) (map_one (scalarRestriction C (homOfLE hV))))
  have hn := (F.natural V U le_rfl (homOfLE hV) (B.equiv r U hU 1)).trans
    (congrArg (F.app V hV) hb)
  exact (congrArg (F.app V hV) hs).trans
    (((F.app V hV).map_smul a _).trans (congrArg (a * ·) hn.symm))

def functionalLocalSection (r : R) (U : Opens C) (hU : U ≤ W r)
    (F : LocalConormalFunctional (E := E) C U) : NormalSection (E := E) C U :=
  B.dualEquiv D r U hU (F.app U le_rfl (B.equiv r U hU 1))

theorem functionalLocalSection_spec (r : R) (U : Opens C) (hU : U ≤ W r)
    (F : LocalConormalFunctional (E := E) C U) :
    normalToFunctional C (B.functionalLocalSection D r U hU F) = F := by
  apply LocalConormalFunctional.ext
  intro V hV s
  have hn := (B.normalBasis D).natural r hU (homOfLE hV)
    (F.app U le_rfl (B.equiv r U hU 1))
  change normalPair C (normalRestriction C (homOfLE hV)
    (B.functionalLocalSection D r U hU F)) s = _
  exact (congrArg (fun f => normalPair C f s) hn).trans
    ((B.normalPair_dualEquiv D r V (hV.trans hU) _ s).trans
      ((mul_comm _ _).trans (B.functional_local_formula r U hU F V hV s).symm))

variable (hc : ∀ p : C, ∃ r, p ∈ W r)

def functionalLocals (U : Opens C) (F : LocalConormalFunctional (E := E) C U) (r : R) :
    NormalSection (E := E) C (U ⊓ W r) :=
  B.functionalLocalSection D r _ inf_le_right (F.restrict (homOfLE inf_le_left))

theorem functionalLocals_compatible (U : Opens C) (F : LocalConormalFunctional (E := E) C U) :
    TopCat.Presheaf.IsCompatible (X := TopCat.of C) (normalTypeSheaf (E := E) C).obj
      (fun r => U ⊓ W r) (B.functionalLocals D U F) := by
  intro r s
  let O := (U ⊓ W r) ⊓ (U ⊓ W s)
  let i : O ⟶ U ⊓ W r := homOfLE inf_le_left
  let j : O ⟶ U ⊓ W s := homOfLE inf_le_right
  apply normalToFunctional_injective C
  exact (normalToFunctional_restrict _ i).trans
    ((congrArg (fun H : LocalConormalFunctional (E := E) C (U ⊓ W r) => H.restrict i)
      (B.functionalLocalSection_spec D r (U ⊓ W r) inf_le_right
        (F.restrict (homOfLE inf_le_left)))).trans
        ((congrArg (fun H : LocalConormalFunctional (E := E) C (U ⊓ W s) => H.restrict j)
          (B.functionalLocalSection_spec D s (U ⊓ W s) inf_le_right
            (F.restrict (homOfLE inf_le_left)))).symm.trans
              (normalToFunctional_restrict _ j).symm))

include B D hc in
theorem exists_functional_section (U : Opens C) (F : LocalConormalFunctional (E := E) C U) :
    ∃ f : NormalSection (E := E) C U, normalToFunctional C f = F := by
  have hcover : U ≤ ⨆ r, U ⊓ W r := by
    intro p hp
    obtain ⟨r, hr⟩ := hc p
    exact Opens.mem_iSup.mpr ⟨r, hp, hr⟩
  obtain ⟨f, hf, _⟩ := (normalTypeSheaf (E := E) C).existsUnique_gluing'
    (fun r => U ⊓ W r) U (fun _ => homOfLE inf_le_left) hcover
      (B.functionalLocals D U F) (B.functionalLocals_compatible D U F)
  refine ⟨f, ?_⟩
  apply LocalConormalFunctional.ext
  intro V hV s
  apply Subtype.ext
  funext p
  obtain ⟨r, hr⟩ := hc p.val
  let O := V ⊓ W r
  let i : O ⟶ V := homOfLE inf_le_left
  let j : O ⟶ U ⊓ W r := homOfLE (fun q hq => ⟨hV hq.1, hq.2⟩)
  let q : O := ⟨p.val, p.property, hr⟩
  have hloc := congrArg (fun H : LocalConormalFunctional (E := E) C (U ⊓ W r) =>
      (H.app O j.le (sectionRestriction C i s)).val q)
    (B.functionalLocalSection_spec D r (U ⊓ W r) inf_le_right
      (F.restrict (homOfLE inf_le_left)))
  have hvalue := congrArg (fun t : NormalSection (E := E) C (U ⊓ W r) =>
    t.val ⟨p.val, hV p.property, hr⟩ (s.val p)) (hf r)
  have hn := congrArg (fun a : ScalarSection (E := E) C O => a.val q)
    (F.natural O V hV i s)
  exact hvalue.trans (hloc.trans hn.symm)

include B D hc in
/-- All natural O_C-linear local functionals arise from a unique normal section. -/
theorem normalToFunctional_bijective (U : Opens C) :
    Function.Bijective (normalToFunctional (E := E) C (U := U)) :=
  ⟨normalToFunctional_injective C U, B.exists_functional_section D hc U⟩

def normalFunctionalEquiv (U : Opens C) :
    NormalSection (E := E) C U ≃ LocalConormalFunctional (E := E) C U :=
  Equiv.ofBijective _ (B.normalToFunctional_bijective D hc U)

end NaturalBasis
end
end Ueda.Conormal
