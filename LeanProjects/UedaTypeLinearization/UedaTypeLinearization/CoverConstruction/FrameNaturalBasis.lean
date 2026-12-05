module

public import UedaTypeLinearization.NormalDualSheafAssembly

/-! Holomorphic point frames give natural bases on every subopen. -/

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

namespace Frame
variable {W : Opens C} (F : Frame (E := E) C W)
  (D : ∀ p : C, PrincipalEquationAt (E := E) C p)

include D in
theorem coordinate_regular (U : Opens C) (hU : U ≤ W) (s : Section (E := E) C U) :
    (scalarLocal (E := E) C).pred
      (fun p : U => (F.atPoint ⟨p.val, hU p.property⟩).symm (s.val p)) := by
  apply (scalarLocal (E := E) C).locality
  intro p
  obtain ⟨V, hpV, a, ha⟩ := scalar_exists_value C p.val
    ((F.atPoint ⟨p.val, hU p.property⟩).symm (s.val p))
  let T := U ⊓ V
  let i : T ⟶ W := homOfLE (inf_le_left.trans hU)
  let j : T ⟶ U := homOfLE inf_le_left
  let k : T ⟶ V := homOfLE inf_le_right
  let t : Section (E := E) C T := scalarRestriction C k a • sectionRestriction C i F.section_
  have ht : t.val ⟨p.val, p.property, hpV⟩ = s.val p := by
    change a.val ⟨p.val, hpV⟩ • F.section_.val ⟨p.val, hU p.property⟩ = _
    rw [ha, F.basis]
    exact ((F.atPoint ⟨p.val, hU p.property⟩).map_smul _ 1).symm.trans
      (by simp only [smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply])
  obtain ⟨O, hO, hpO, hOT, hOU, he⟩ :=
    t.eq_near_of_value_eq s p.val ⟨p.property, hpV⟩ p.property (D p.val) ht
  let L := centerOpen C O hO
  let l : L ⟶ U := homOfLE (fun q hq => hOU q ⟨q.property, hq⟩)
  let m : L ⟶ V := homOfLE (fun q hq => (hOT q ⟨q.property, hq⟩).2)
  refine ⟨L, hpO, l, ?_⟩
  have hv : (fun q : L => (F.atPoint ⟨q.val, hU (l.le q.property)⟩).symm
      (s.val ⟨q.val, l.le q.property⟩)) = (scalarRestriction C m a).val := by
    funext q
    apply (F.atPoint ⟨q.val, hU (l.le q.property)⟩).injective
    have hq := he q.val ⟨q.val.property, q.property⟩
    change a.val ⟨q.val, m.le q.property⟩ • F.section_.val
      ⟨q.val, hU (l.le q.property)⟩ = s.val ⟨q.val, l.le q.property⟩ at hq
    exact ((F.atPoint ⟨q.val, hU (l.le q.property)⟩).apply_symm_apply _).trans
      (hq.symm.trans ((congrArg (a.val ⟨q.val, m.le q.property⟩ • ·) (F.basis _)).trans
        (((F.atPoint ⟨q.val, hU (l.le q.property)⟩).map_smul _ 1).symm.trans
          (congrArg (F.atPoint ⟨q.val, hU (l.le q.property)⟩) (mul_one _)))))
  exact (congrArg (fun f : ∀ q : L, PointRing (E := E) C q.val =>
    (scalarLocal (E := E) C).pred f) hv).mpr (scalarRestriction C m a).property

def coefficient (U : Opens C) (hU : U ≤ W) (s : Section (E := E) C U) :
    ScalarSection (E := E) C U :=
  ⟨fun p => (F.atPoint ⟨p.val, hU p.property⟩).symm (s.val p), F.coordinate_regular D U hU s⟩

def basisLinear (U : Opens C) (hU : U ≤ W) :
    ScalarSection (E := E) C U →ₗ[ScalarSection (E := E) C U] Section (E := E) C U where
  toFun a := a • sectionRestriction C (homOfLE hU) F.section_
  map_add' a b := add_smul a b _
  map_smul' a b := mul_smul a b _

theorem basisLinear_value (U : Opens C) (hU : U ≤ W) (a : ScalarSection (E := E) C U) (p : U) :
    (F.basisLinear U hU a).val p = F.atPoint ⟨p.val, hU p.property⟩ (a.val p) := by
  change a.val p • F.section_.val ⟨p.val, hU p.property⟩ = _
  rw [F.basis, ← map_smul]
  exact congrArg (F.atPoint ⟨p.val, hU p.property⟩) (mul_one _)

def sectionEquiv (U : Opens C) (hU : U ≤ W) :
    ScalarSection (E := E) C U ≃ₗ[ScalarSection (E := E) C U] Section (E := E) C U :=
  { F.basisLinear U hU with
    invFun := F.coefficient D U hU
    left_inv := fun a => by
      apply Subtype.ext
      funext p
      exact (congrArg (F.atPoint ⟨p.val, hU p.property⟩).symm
        (F.basisLinear_value U hU a p)).trans ((F.atPoint _).symm_apply_apply _)
    right_inv := fun s => by
      apply Subtype.ext
      funext p
      exact (F.basisLinear_value U hU (F.coefficient D U hU s) p).trans
        ((F.atPoint _).apply_symm_apply _) }

theorem sectionEquiv_restrict {U V : Opens C} (hV : V ≤ W) (i : U ⟶ V)
    (a : ScalarSection (E := E) C V) :
    sectionRestriction C i (F.sectionEquiv D V hV a) =
      F.sectionEquiv D U (i.le.trans hV) (scalarRestriction C i a) := rfl

end Frame

def framesNaturalBasis {W : R → Opens C} (F : ∀ r, Frame (E := E) C (W r))
    (D : ∀ p : C, PrincipalEquationAt (E := E) C p) : NaturalBasis (E := E) C W where
  equiv r U hU := (F r).sectionEquiv D U hU
  natural r U V hV i a := (F r).sectionEquiv_restrict D hV i a

theorem framesNaturalBasis_generator {W : R → Opens C} (F : ∀ r, Frame (E := E) C (W r))
    (D : ∀ p : C, PrincipalEquationAt (E := E) C p) (r : R) :
    (framesNaturalBasis F D).generator r = (F r).section_ := by
  change (1 : ScalarSection (E := E) C (W r)) • sectionRestriction C (homOfLE le_rfl) (F r).section_ = _
  exact (one_smul _ _).trans rfl

end
end Ueda.Conormal
