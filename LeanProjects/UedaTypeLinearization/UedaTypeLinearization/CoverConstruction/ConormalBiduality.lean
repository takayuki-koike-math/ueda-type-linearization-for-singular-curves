module

public import UedaTypeLinearization.CoverConstruction.ClassicalConormalBasis

/-! Evaluation identifies the conormal sheaf with the dual of its actual normal sheaf. -/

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

structure LocalNormalFunctional (C : Set X) (U : Opens C) where
  app : ∀ (V : Opens C), V ≤ U →
    NormalSection (E := E) C V →ₗ[ScalarSection (E := E) C V] ScalarSection (E := E) C V
  natural : ∀ (V W : Opens C) (hW : W ≤ U) (i : V ⟶ W) (s : NormalSection (E := E) C W),
    scalarRestriction C i (app W hW s) = app V (i.le.trans hW) (normalRestriction C i s)

namespace LocalNormalFunctional
@[ext] theorem ext {U : Opens C} {f g : LocalNormalFunctional (E := E) C U}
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

def restrict {U V : Opens C} (F : LocalNormalFunctional (E := E) C V) (i : U ⟶ V) :
    LocalNormalFunctional (E := E) C U where
  app W hW := F.app W (hW.trans i.le)
  natural W T hT j s := F.natural W T (hT.trans i.le) j s
end LocalNormalFunctional

def conormalPairLinear {U : Opens C} (s : Section (E := E) C U) :
    NormalSection (E := E) C U →ₗ[ScalarSection (E := E) C U] ScalarSection (E := E) C U where
  toFun f := normalPair C f s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def conormalToFunctional {U : Opens C} (s : Section (E := E) C U) :
    LocalNormalFunctional (E := E) C U where
  app V hV := conormalPairLinear (sectionRestriction C (homOfLE hV) s)
  natural _ _ _ _ _ := rfl

theorem conormalToFunctional_restrict {U V : Opens C} (s : Section (E := E) C V) (i : U ⟶ V) :
    conormalToFunctional (sectionRestriction C i s) = (conormalToFunctional s).restrict i := rfl

namespace NaturalBasis
variable {W : R → Opens C} (B : NaturalBasis (E := E) C W)
  (D : ∀ p : C, PrincipalEquationAt (E := E) C p)
  (hc : ∀ p : C, ∃ r, p ∈ W r)

include B D hc in
theorem conormalToFunctional_injective (U : Opens C) :
    Function.Injective (conormalToFunctional (E := E) (C := C) (U := U)) := by
  intro s t h
  apply Subtype.ext
  funext p
  obtain ⟨r, hr⟩ := hc p.val
  let V := U ⊓ W r
  let q : V := ⟨p.val, p.property, hr⟩
  have hv := congrArg (fun F : LocalNormalFunctional (E := E) C U =>
    (F.app V inf_le_left (B.dualGenerator D r V inf_le_right)).val q) h
  exact (B.pointEquiv D r ⟨p.val, hr⟩).symm.injective hv

theorem normal_functional_formula (r : R) (U : Opens C) (hU : U ≤ W r)
    (F : LocalNormalFunctional (E := E) C U) (V : Opens C) (hV : V ≤ U)
    (s : NormalSection (E := E) C V) :
    F.app V hV s = scalarSectionProduct V ((B.dualEquiv D r V (hV.trans hU)).symm s)
      (scalarRestriction C (homOfLE hV) (F.app U le_rfl (B.dualEquiv D r U hU 1))) := by
  let a : ScalarSection (E := E) C V := (B.dualEquiv D r V (hV.trans hU)).symm s
  have hs : s = a • B.dualEquiv D r V (hV.trans hU) 1 := by
    exact ((B.dualEquiv D r V (hV.trans hU)).apply_symm_apply s).symm.trans
      (by simpa only [smul_eq_mul, mul_one] using (B.dualEquiv D r V (hV.trans hU)).map_smul a 1)
  have hb : normalRestriction C (homOfLE hV) (B.dualEquiv D r U hU 1) =
      B.dualEquiv D r V (hV.trans hU) 1 :=
    ((B.normalBasis D).natural r hU (homOfLE hV) 1).trans
      (congrArg (B.dualEquiv D r V (hV.trans hU)) (map_one (scalarRestriction C (homOfLE hV))))
  have hn := (F.natural V U le_rfl (homOfLE hV) (B.dualEquiv D r U hU 1)).trans
    (congrArg (F.app V hV) hb)
  exact (congrArg (F.app V hV) hs).trans
    (((F.app V hV).map_smul a _).trans (congrArg (a * ·) hn.symm))

theorem pair_basis (r : R) (U : Opens C) (hU : U ≤ W r)
    (f : NormalSection (E := E) C U) (a : ScalarSection (E := E) C U) :
    normalPair C f (B.equiv r U hU a) =
      scalarSectionProduct U ((B.dualEquiv D r U hU).symm f) a := by
  have hs : B.equiv r U hU a = a • B.equiv r U hU 1 := by
    simpa only [smul_eq_mul, mul_one] using (B.equiv r U hU).map_smul a 1
  exact (congrArg (normalPair C f) hs).trans
    ((normalPairLinear C f).map_smul a _ |>.trans (mul_comm _ _))

def bidualLocalSection (r : R) (U : Opens C) (hU : U ≤ W r)
    (F : LocalNormalFunctional (E := E) C U) : Section (E := E) C U :=
  B.equiv r U hU (F.app U le_rfl (B.dualEquiv D r U hU 1))

theorem bidualLocalSection_spec (r : R) (U : Opens C) (hU : U ≤ W r)
    (F : LocalNormalFunctional (E := E) C U) :
    conormalToFunctional (B.bidualLocalSection D r U hU F) = F := by
  apply LocalNormalFunctional.ext
  intro V hV f
  have hn := B.natural r hU (homOfLE hV) (F.app U le_rfl (B.dualEquiv D r U hU 1))
  change normalPair C f (sectionRestriction C (homOfLE hV) (B.bidualLocalSection D r U hU F)) = _
  exact (congrArg (normalPair C f) hn).trans
    ((B.pair_basis D r V (hV.trans hU) f _).trans
      (B.normal_functional_formula D r U hU F V hV f).symm)

def bidualLocals (U : Opens C) (F : LocalNormalFunctional (E := E) C U) (r : R) :
    Section (E := E) C (U ⊓ W r) :=
  B.bidualLocalSection D r _ inf_le_right (F.restrict (homOfLE inf_le_left))

include hc in
theorem bidualLocals_compatible (U : Opens C) (F : LocalNormalFunctional (E := E) C U) :
    TopCat.Presheaf.IsCompatible (X := TopCat.of C) (sheaf (E := E) C).obj
      (fun r => U ⊓ W r) (B.bidualLocals D U F) := by
  intro r s
  let O := (U ⊓ W r) ⊓ (U ⊓ W s)
  let i : O ⟶ U ⊓ W r := homOfLE inf_le_left
  let j : O ⟶ U ⊓ W s := homOfLE inf_le_right
  apply B.conormalToFunctional_injective D hc
  exact (conormalToFunctional_restrict _ i).trans
    ((congrArg (fun H : LocalNormalFunctional (E := E) C (U ⊓ W r) => H.restrict i)
      (B.bidualLocalSection_spec D r (U ⊓ W r) inf_le_right
        (F.restrict (homOfLE inf_le_left)))).trans
        ((congrArg (fun H : LocalNormalFunctional (E := E) C (U ⊓ W s) => H.restrict j)
          (B.bidualLocalSection_spec D s (U ⊓ W s) inf_le_right
            (F.restrict (homOfLE inf_le_left)))).symm.trans
              (conormalToFunctional_restrict _ j).symm))

include B D hc in
theorem exists_bidual_section (U : Opens C) (F : LocalNormalFunctional (E := E) C U) :
    ∃ s : Section (E := E) C U, conormalToFunctional s = F := by
  have hcover : U ≤ ⨆ r, U ⊓ W r := by
    intro p hp
    obtain ⟨r, hr⟩ := hc p
    exact Opens.mem_iSup.mpr ⟨r, hp, hr⟩
  obtain ⟨s, hs, _⟩ := (sheaf (E := E) C).existsUnique_gluing'
    (fun r => U ⊓ W r) U (fun _ => homOfLE inf_le_left) hcover
      (B.bidualLocals D U F) (B.bidualLocals_compatible D hc U F)
  refine ⟨s, ?_⟩
  apply LocalNormalFunctional.ext
  intro V hV f
  apply Subtype.ext
  funext p
  obtain ⟨r, hr⟩ := hc p.val
  let O := V ⊓ W r
  let i : O ⟶ V := homOfLE inf_le_left
  let j : O ⟶ U ⊓ W r := homOfLE (fun q hq => ⟨hV hq.1, hq.2⟩)
  let q : O := ⟨p.val, p.property, hr⟩
  have hloc := congrArg (fun H : LocalNormalFunctional (E := E) C (U ⊓ W r) =>
      (H.app O j.le (normalRestriction C i f)).val q)
    (B.bidualLocalSection_spec D r (U ⊓ W r) inf_le_right (F.restrict (homOfLE inf_le_left)))
  have hvalue := congrArg (fun t : Section (E := E) C (U ⊓ W r) =>
    f.val p (t.val ⟨p.val, hV p.property, hr⟩)) (hs r)
  have hn := congrArg (fun a : ScalarSection (E := E) C O => a.val q) (F.natural O V hV i f)
  exact hvalue.trans (hloc.trans hn.symm)

include B D hc in
theorem conormalToFunctional_bijective (U : Opens C) :
    Function.Bijective (conormalToFunctional (E := E) (C := C) (U := U)) :=
  ⟨B.conormalToFunctional_injective D hc U, B.exists_bidual_section D hc U⟩

def conormalFunctionalEquiv (U : Opens C) :
    Section (E := E) C U ≃ LocalNormalFunctional (E := E) C U :=
  Equiv.ofBijective _ (B.conormalToFunctional_bijective D hc U)

end NaturalBasis
end
end Ueda.Conormal
