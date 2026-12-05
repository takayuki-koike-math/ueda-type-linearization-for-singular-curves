module

public import UedaTypeLinearization.CoverConstruction.NormalUnitaryReverse

/-! The actual normal and conormal sheaf classes are unitary flat simultaneously. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.Conormal
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  (C : Set X) (hC : Geometry.ReducedAnalyticCurve C)
  (hCartier : Background.ReducedCurveLocalEquations X)
  (hReduced : Background.ReducedCurveGeneratorsReduced X)

include hC hCartier hReduced
theorem classical_biduality : Biduality (E := ℂ × ℂ) C :=
  Geometry.classical_conormal_reflexive C hC hCartier hReduced

theorem conormal_unitary_of_normal_unitary
    (hflat : IsUnitaryFlatClass C (normalOrdinaryClass C)) :
    IsUnitaryFlatClass C (conormalOrdinaryClass C) := by
  obtain ⟨Λ, V, hV, M, ⟨F⟩, ⟨e⟩⟩ := (normal_unitary_iff_presentation C).mp hflat
  let D := fun p : C => (hCartier C hC p).some.toPrincipal
  let T := F.recoveredPresentation e (classical_biduality C hC hCartier hReduced) D
  exact ⟨Λ, V, hV, moduleSheaf C, ⟨T⟩, rfl⟩

theorem normal_unitary_iff_conormal_unitary :
    IsUnitaryFlatClass C (normalOrdinaryClass C) ↔ IsUnitaryFlatClass C (conormalOrdinaryClass C) :=
  ⟨conormal_unitary_of_normal_unitary C hC hCartier hReduced,
    normal_unitary_of_conormal_unitary C hCartier hC⟩

theorem exists_center_frames_of_normal_unitary_class
    (hflat : IsUnitaryFlatClass C (normalOrdinaryClass C)) :
    ∃ (Λ : Type) (V : Λ → Set X) (hV : ∀ a, IsOpen (V a)), C ⊆ ⋃ a, V a ∧
      ∃ frames : ∀ a, Frame (E := ℂ × ℂ) C (centerOpen C (V a) (hV a)),
        Nonempty (CenterFlatFraming C V hV frames) :=
  exists_center_frames_of_unitary_class C hCartier hC
    (conormal_unitary_of_normal_unitary C hC hCartier hReduced hflat)

end
end Ueda.Conormal
