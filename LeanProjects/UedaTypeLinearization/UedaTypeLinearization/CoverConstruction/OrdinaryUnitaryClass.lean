module

public import UedaTypeLinearization.CoverConstruction.UnitarySheafFraming

/-! Unitary flatness at the level of actual ordinary O_C-module-sheaf isomorphism classes. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.Conormal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option Elab.async false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  (C : Set X)

def ordinaryModuleIsoSetoid : Setoid (SheafOfModules.{0} (scalarRingSheaf (E := ℂ × ℂ) C)) where
  r M N := Nonempty (M ≅ N)
  iseqv := {
    refl M := ⟨Iso.refl M⟩
    symm := fun ⟨e⟩ => ⟨e.symm⟩
    trans := fun ⟨e⟩ ⟨f⟩ => ⟨e ≪≫ f⟩ }

abbrev OrdinaryModuleClass := Quotient (ordinaryModuleIsoSetoid C)

def ordinaryClassOf (M : SheafOfModules.{0} (scalarRingSheaf (E := ℂ × ℂ) C)) : OrdinaryModuleClass C :=
  Quotient.mk _ M

theorem ordinaryClass_eq_iff_iso (M N : SheafOfModules.{0} (scalarRingSheaf (E := ℂ × ℂ) C)) :
    ordinaryClassOf C M = ordinaryClassOf C N ↔ Nonempty (M ≅ N) := Quotient.eq

def IsUnitaryFlatClass (L : OrdinaryModuleClass C) : Prop :=
  ∃ (Λ : Type) (V : Λ → Set X) (hV : ∀ a, IsOpen (V a))
    (M : SheafOfModules.{0} (scalarRingSheaf (E := ℂ × ℂ) C)),
    Nonempty (UnitarySheafPresentation C V hV M) ∧ ordinaryClassOf C M = L

def conormalOrdinaryClass : OrdinaryModuleClass C := ordinaryClassOf C (moduleSheaf (E := ℂ × ℂ) C)

theorem conormal_unitary_iff_presentation : IsUnitaryFlatClass C (conormalOrdinaryClass C) ↔
    ∃ (Λ : Type) (V : Λ → Set X) (hV : ∀ a, IsOpen (V a))
      (M : SheafOfModules.{0} (scalarRingSheaf (E := ℂ × ℂ) C)),
      Nonempty (UnitarySheafPresentation C V hV M) ∧ Nonempty (M ≅ moduleSheaf (E := ℂ × ℂ) C) := by
  constructor
  · rintro ⟨Λ, V, hV, M, hT, hM⟩
    exact ⟨Λ, V, hV, M, hT, (ordinaryClass_eq_iff_iso C M _).mp hM⟩
  · rintro ⟨Λ, V, hV, M, hT, he⟩
    exact ⟨Λ, V, hV, M, hT, (ordinaryClass_eq_iff_iso C M _).mpr he⟩

theorem exists_center_frames_of_unitary_class
    (hCartier : Background.ReducedCurveLocalEquations X) (hC : Geometry.ReducedAnalyticCurve C)
    (hflat : IsUnitaryFlatClass C (conormalOrdinaryClass C)) :
    ∃ (Λ : Type) (V : Λ → Set X) (hV : ∀ a, IsOpen (V a)), C ⊆ ⋃ a, V a ∧
      ∃ frames : ∀ a, Frame (E := ℂ × ℂ) C (centerOpen C (V a) (hV a)),
        Nonempty (CenterFlatFraming C V hV frames) := by
  obtain ⟨Λ, V, hV, M, ⟨T⟩, ⟨e⟩⟩ := (conormal_unitary_iff_presentation C).mp hflat
  let D := fun p : C => (hCartier C hC p).some.toPrincipal
  exact ⟨Λ, V, hV, T.covers, T.frames e D, ⟨T.centerFraming e D⟩⟩

end
end Ueda.Conormal
