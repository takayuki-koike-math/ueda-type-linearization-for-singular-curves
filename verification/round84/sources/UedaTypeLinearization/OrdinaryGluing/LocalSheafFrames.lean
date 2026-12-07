module

public import UedaTypeLinearization.OrdinaryGluing.CohomologyRefinement


/-! Natural local bases on every subopen, and actual rank-one module-sheaf classes. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.OrdinaryGluing
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option synthInstance.maxHeartbeats 200000
set_option Elab.async false
set_option maxHeartbeats 800000
set_option Elab.async false

variable {X R : Type}
  [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  (C : Set X) (W : R → Opens C)

abbrev LocalBasis (M : SheafOfModules (sectionRingSheaf C)) :=
  Formal.LocalBasisData (sectionRingPresheaf C) M.val W

namespace Descent
variable (t : ∀ r s, (SectionRing C (W r ⊓ W s))ˣ)
  (ht : CocycleLaw C W t)

def localOnUnits (r : R) (U : Opens C) (hU : U ≤ W r) (s : R) :
    (SectionRing C (onOpen C W U s))ˣ :=
  Units.map (sectionRingRestriction C
    (homOfLE (show U ⊓ W s ≤ W r ⊓ W s from fun _ h => ⟨hU h.1, h.2⟩))).toMonoidHom
    (t r s)⁻¹

include ht in
theorem localOnUnits_equation (r : R) (U : Opens C) (hU : U ≤ W r) :
    UnitDescentEquation C (onOpen C W U) (transitionOn C W t U) (localOnUnits C W t r U hU) := by
  intro s k p hs hk
  exact Formal.Descent.inverse_triangle _ _ _ _ _ (ht r s k p (hU hs.1) hs.2 hk.2)
    (point_inv_val C (t r s) ⟨p, hU hs.1, hs.2⟩)
    (point_val_inv C (t r k) ⟨p, hU hs.1, hk.2⟩)

def localOnEquiv (r : R) (U : Opens C) (hU : U ≤ W r) :
    SectionRing C U ≃ₗ[SectionRing C U] Sections C W t U :=
  globalDescentEquiv C U (onOpen C W U) (fun _ => inf_le_left)
    (transitionOn C W t U) (localOnUnits C W t r U hU) (localOnUnits_equation C W t ht r U hU)
    (fun p => ⟨r, p.property, hU p.property⟩)

theorem localOnEquiv_naturality (r : R) {U V : Opens C} (hV : V ≤ W r) (i : U ⟶ V)
    (a : SectionRing C V) :
    restrict C W t i (localOnEquiv C W t ht r V hV a) =
      localOnEquiv C W t ht r U (i.le.trans hV) (sectionRingRestriction C i a) := rfl

def localBasis : LocalBasis C W (moduleSheaf C W t) where
  equiv := localOnEquiv C W t ht
  natural := localOnEquiv_naturality C W t ht

end Descent

abbrev LocallyRankOne (M : SheafOfModules (sectionRingSheaf C)) : Prop :=
  Conormal.OrdinaryLocallyRankOne C M
abbrev LineSheaf := Ordinary.LineSheaf C
abbrev lineIsoSetoid := Ordinary.lineIsoSetoid C
abbrev LineClass := Ordinary.PicardClass C

namespace Cech
variable (hcover : ∀ p : C, ∃ r, p ∈ W r)

def lineSheaf (a : Cocycle C W) : LineSheaf C :=
 ⟨Descent.moduleSheaf C W a.val, R, W, hcover, ⟨Descent.localBasis C W a.val a.property⟩⟩

def toLineClass : Class C W → LineClass C :=
  Quotient.lift (fun a => Quotient.mk _ (lineSheaf C W hcover a)) (by
    intro a b h
    apply Quotient.sound
    exact (class_eq_iff_sheafIso C W a b).mp (Quotient.sound h))

theorem toLineClass_injective : Function.Injective (toLineClass C W hcover) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro a b h
  exact (class_eq_iff_sheafIso C W a b).mpr (Quotient.exact h)

theorem toLineClass_refinement {S : Type} {V : S → Opens C} (F : Descent.Refinement C W V)
    (a : Class C W) :
    toLineClass C V F.covers (F.pullClass a) = toLineClass C W hcover a := by
  refine Quotient.inductionOn a ?_
  intro a
  exact Quotient.sound ⟨(F.sheafIso a.val a.property).symm⟩

end Cech
end
end Ueda.OrdinaryGluing
