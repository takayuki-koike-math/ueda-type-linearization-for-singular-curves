module

public import UedaTypeLinearization.Formal.CohomologyRefinement

/-! Natural local bases on every subopen, and actual rank-one module-sheaf classes. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option Elab.async false

structure LocalBasisData {Y R : Type} [TopologicalSpace Y]
    (Q : (Opens Y)ᵒᵖ ⥤ RingCat) (M : PresheafOfModules Q) (W : R → Opens Y) where
  equiv : ∀ r (U : Opens Y), U ≤ W r →
    (Q.obj (op U)) ≃ₗ[Q.obj (op U)] M.obj (op U)
  natural : ∀ r {U V : Opens Y} (hV : V ≤ W r) (i : U ⟶ V) (a : Q.obj (op V)),
    M.map i.op (equiv r V hV a) = equiv r U (i.le.trans hV) (Q.map i.op a)

variable {E X R : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  (C : Set X) (W : R → Opens C)

abbrev LocalBasis (M : SheafOfModules (sectionRingSheaf (E := E) C)) :=
  LocalBasisData (sectionRingPresheaf (E := E) C) M.val W

namespace Descent
variable (t : ∀ r s, (SectionRing (E := E) C (W r ⊓ W s))ˣ)
  (ht : CocycleLaw C W t)

def localOnUnits (r : R) (U : Opens C) (hU : U ≤ W r) (s : R) :
    (SectionRing (E := E) C (onOpen C W U s))ˣ :=
  Units.map (sectionRingRestriction (E := E) C
    (homOfLE (show U ⊓ W s ≤ W r ⊓ W s from fun _ h => ⟨hU h.1, h.2⟩))).toMonoidHom
    (t r s)⁻¹

include ht in
theorem localOnUnits_equation (r : R) (U : Opens C) (hU : U ≤ W r) :
    UnitDescentEquation C (onOpen C W U) (transitionOn C W t U) (localOnUnits C W t r U hU) := by
  intro s k p hs hk n
  exact inverse_triangle _ _ _ _ _ (ht r s k p (hU hs.1) hs.2 hk.2 n)
    (jet_inv_val (E := E) C (t r s) n ⟨p, hU hs.1, hs.2⟩)
    (jet_val_inv (E := E) C (t r k) n ⟨p, hU hs.1, hk.2⟩)

def localOnEquiv (r : R) (U : Opens C) (hU : U ≤ W r) :
    SectionRing (E := E) C U ≃ₗ[SectionRing (E := E) C U] Sections C W t U :=
  globalDescentEquiv (E := E) C U (onOpen C W U) (fun _ => inf_le_left)
    (transitionOn C W t U) (localOnUnits C W t r U hU) (localOnUnits_equation C W t ht r U hU)
    (fun p => ⟨r, p.property, hU p.property⟩)

theorem localOnEquiv_naturality (r : R) {U V : Opens C} (hV : V ≤ W r) (i : U ⟶ V)
    (a : SectionRing (E := E) C V) :
    restrict C W t i (localOnEquiv C W t ht r V hV a) =
      localOnEquiv C W t ht r U (i.le.trans hV) (sectionRingRestriction (E := E) C i a) := rfl

def localBasis : LocalBasis C W (moduleSheaf C W t) where
  equiv := localOnEquiv C W t ht
  natural := localOnEquiv_naturality C W t ht

end Descent

def LocallyRankOne (M : SheafOfModules (sectionRingSheaf (E := E) C)) : Prop :=
  ∃ R : Type, ∃ W : R → Opens C, (∀ p : C, ∃ r, p ∈ W r) ∧ Nonempty (LocalBasis C W M)

abbrev LineSheaf := {M : SheafOfModules (sectionRingSheaf (E := E) C) // LocallyRankOne C M}

def lineIsoSetoid : Setoid (LineSheaf (E := E) C) where
  r M N := Nonempty (M.val ≅ N.val)
  iseqv := {
    refl M := ⟨Iso.refl M.val⟩
    symm := fun ⟨e⟩ => ⟨e.symm⟩
    trans := fun ⟨e⟩ ⟨f⟩ => ⟨e ≪≫ f⟩ }

abbrev LineClass := Quotient (lineIsoSetoid (E := E) C)

namespace Cech
variable (hcover : ∀ p : C, ∃ r, p ∈ W r)

def lineSheaf (a : Cocycle (E := E) C W) : LineSheaf (E := E) C :=
  ⟨Descent.moduleSheaf C W a.val, R, W, hcover, ⟨Descent.localBasis C W a.val a.property⟩⟩

def toLineClass : Class (E := E) C W → LineClass (E := E) C :=
  Quotient.lift (fun a => Quotient.mk _ (lineSheaf C W hcover a)) (by
    intro a b h
    apply Quotient.sound
    exact (class_eq_iff_sheafIso C W a b).mp (Quotient.sound h))

theorem toLineClass_injective : Function.Injective (toLineClass (E := E) C W hcover) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro a b h
  exact (class_eq_iff_sheafIso C W a b).mpr (Quotient.exact h)

theorem toLineClass_refinement {S : Type} {V : S → Opens C} (F : Descent.Refinement C W V)
    (a : Class (E := E) C W) :
    toLineClass C V F.covers (F.pullClass a) = toLineClass C W hcover a := by
  refine Quotient.inductionOn a ?_
  intro a
  exact Quotient.sound ⟨(F.sheafIso a.val a.property).symm⟩

end Cech
end
end Ueda.Formal
