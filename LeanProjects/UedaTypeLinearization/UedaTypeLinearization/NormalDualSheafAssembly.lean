module

public import UedaTypeLinearization.CoverConstruction.NormalSheafHom
public import UedaTypeLinearization.CoverConstruction.NormalUnitaryPresentation

/-! The actual normal dual sheaf and its unitary flat class, from ordinary sheaf data. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Conormal
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  (C : Set X)

def normalOrdinaryClass : OrdinaryModuleClass C :=
  ordinaryClassOf C (normalModuleSheaf (E := ℂ × ℂ) C)

theorem normal_unitary_of_conormal_unitary
    (hCartier : Background.ReducedCurveLocalEquations X) (hC : Geometry.ReducedAnalyticCurve C)
    (hflat : IsUnitaryFlatClass C (conormalOrdinaryClass C)) :
    IsUnitaryFlatClass C (normalOrdinaryClass C) := by
  obtain ⟨Λ, V, hV, M, ⟨F⟩, ⟨e⟩⟩ := (conormal_unitary_iff_presentation C).mp hflat
  exact F.normal_class_unitary e (fun p => (hCartier C hC p).some.toPrincipal)

/-- The section-to-morphism comparison is intrinsic; no choice of a trivialization
appears in this map. A local unitary presentation proves it is bijective. -/
theorem normal_section_is_sheaf_hom
    (hCartier : Background.ReducedCurveLocalEquations X) (hC : Geometry.ReducedAnalyticCurve C)
    (hflat : IsUnitaryFlatClass C (conormalOrdinaryClass C)) (U : Opens C) :
    Function.Bijective (normalToFunctional (E := ℂ × ℂ) C (U := U)) := by
  obtain ⟨Λ, V, hV, M, ⟨F⟩, ⟨e⟩⟩ := (conormal_unitary_iff_presentation C).mp hflat
  let D := fun p : C => (hCartier C hC p).some.toPrincipal
  have hc : ∀ p : C, ∃ a, p ∈ centerOpen C (V a) (hV a) := by
    intro p
    obtain ⟨a, ha⟩ := mem_iUnion.mp (F.covers p.property)
    exact ⟨a, ha⟩
  exact (F.conormalBasis e).normalToFunctional_bijective D hc U

theorem normal_unitary_iff_presentation : IsUnitaryFlatClass C (normalOrdinaryClass C) ↔
    ∃ (Λ : Type) (V : Λ → Set X) (hV : ∀ a, IsOpen (V a))
      (M : SheafOfModules.{0} (scalarRingSheaf (E := ℂ × ℂ) C)),
      Nonempty (UnitarySheafPresentation C V hV M) ∧
        Nonempty (M ≅ normalModuleSheaf (E := ℂ × ℂ) C) := by
  constructor
  · rintro ⟨Λ, V, hV, M, hT, hM⟩
    exact ⟨Λ, V, hV, M, hT, (ordinaryClass_eq_iff_iso C M _).mp hM⟩
  · rintro ⟨Λ, V, hV, M, hT, he⟩
    exact ⟨Λ, V, hV, M, hT, (ordinaryClass_eq_iff_iso C M _).mpr he⟩

end
end Ueda.Conormal
