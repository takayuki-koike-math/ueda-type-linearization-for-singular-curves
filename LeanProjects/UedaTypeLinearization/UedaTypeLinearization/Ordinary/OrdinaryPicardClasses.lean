module

public import UedaTypeLinearization.CartierNormalIdentificationAssembly

/-! Ordinary Picard classes are isomorphism classes of actual locally free
rank-one O_C-module sheaves, distinct from the formal Picard group. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Ordinary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option Elab.async false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] (C : Set X)

abbrev LineSheaf := {M : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C) //
  Conormal.OrdinaryLocallyRankOne C M}

def lineIsoSetoid : Setoid (LineSheaf C) where
  r M N := Nonempty (M.val ≅ N.val)
  iseqv := ⟨fun M => ⟨Iso.refl M.val⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e ≪≫ f⟩⟩

abbrev PicardClass := Quotient (lineIsoSetoid C)

def classOf (M : LineSheaf C) : PicardClass C := Quotient.mk _ M

theorem class_eq_iff_iso (M N : LineSheaf C) :
    classOf C M = classOf C N ↔ Nonempty (M.val ≅ N.val) := Quotient.eq

def forgetClass : PicardClass C → Conormal.OrdinaryModuleClass C :=
  Quotient.map (fun M => M.val) (fun _ _ h => h)

theorem forgetClass_injective : Function.Injective (forgetClass C) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro M N h
  exact Quotient.sound ((Conormal.ordinaryClass_eq_iff_iso C M.val N.val).mp h)

def unitLine : LineSheaf C :=
  ⟨SheafOfModules.unit (Conormal.scalarRingSheaf (E := ℂ × ℂ) C),
    ⟨PUnit, fun _ => ⊤, fun _ => ⟨PUnit.unit, mem_univ _⟩,
      ⟨{ equiv := fun _ _ _ => LinearEquiv.refl _ _, natural := by intros; rfl }⟩⟩⟩

def scalarCommRingPresheaf : (Opens C)ᵒᵖ ⥤ CommRingCat where
  obj U := CommRingCat.of (Conormal.ScalarSection (E := ℂ × ℂ) C U.unop)
  map i := CommRingCat.ofHom (Conormal.scalarRestriction C i.unop)
  map_id _ := by ext a p; rfl
  map_comp _ _ := by ext a p; rfl

abbrev SheafBilinear (M N P : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C)) :=
  Formal.BilinearData (scalarCommRingPresheaf C) M.val N.val P.val

def IsTensorPairing {M N T : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C)}
    (μ : SheafBilinear C M N T) : Prop :=
  ∀ (P : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (B : SheafBilinear C M N P),
    ∃! h : T ⟶ P, ∀ U m n, h.val.app (op U) (μ.app U m n) = B.app U m n

def TensorRepresents (x y z : PicardClass C) : Prop :=
  ∃ M N T : LineSheaf C, classOf C M = x ∧ classOf C N = y ∧ classOf C T = z ∧
    ∃ μ : SheafBilinear C M.val N.val T.val, IsTensorPairing C μ

end
end Ueda.Ordinary

namespace Ueda.Conormal.UnitarySheafPresentation
noncomputable section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
variable {X Λ : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  {C : Set X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {M : SheafOfModules.{0} (scalarRingSheaf (E := ℂ × ℂ) C)}
  (T : UnitarySheafPresentation C V hV M)

include T in
theorem locally_free : OrdinaryLocallyRankOne C M :=
  ⟨Λ, fun a => centerOpen C (V a) (hV a),
    fun p => by obtain ⟨a, ha⟩ := mem_iUnion.mp (T.covers p.property); exact ⟨a, ha⟩, ⟨T.basis⟩⟩

def lineSheaf : Ordinary.LineSheaf C := ⟨M, T.locally_free⟩

def picardClass : Ordinary.PicardClass C := Ordinary.classOf C T.lineSheaf

end
end Ueda.Conormal.UnitarySheafPresentation
