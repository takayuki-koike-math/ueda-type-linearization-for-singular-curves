module

public import UedaTypeLinearization.OrdinaryGluing.UnitCohomology


/-! The ordinary Cech quotient detects actual isomorphisms of module sheaves. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.OrdinaryGluing.Cech
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option synthInstance.maxHeartbeats 200000
set_option Elab.async false
set_option maxHeartbeats 800000
variable {X R : Type}
  [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  (C : Set X) (W : R → Opens C)

theorem class_eq_iff_gauge (a b : Cocycle C W) :
    classOf C W a = classOf C W b ↔ ∃ u, Descent.GaugeEquation C W a.val b.val u := by
  have hq : classOf C W a = classOf C W b ↔ a / b ∈ coboundaries C W :=
    QuotientGroup.eq_iff_div_mem
  exact hq.trans ((mem_coboundaries_iff C W (a / b)).trans
    (exists_congr (fun u => Descent.quotientEquation_iff_gauge C W a.val b.val u)))

theorem class_eq_iff_sheafIso (a b : Cocycle C W) :
    classOf C W a = classOf C W b ↔
      Nonempty (Descent.moduleSheaf C W a.val ≅ Descent.moduleSheaf C W b.val) :=
  (class_eq_iff_gauge C W a b).trans
    (Descent.sheafIso_iff_gauge C W a.val b.val a.property b.property).symm

theorem class_eq_one_iff_sheafTrivial (hcover : ∀ p : C, ∃ r, p ∈ W r)
    (a : Cocycle C W) :
    classOf C W a = 1 ↔
      Nonempty (SheafOfModules.unit (sectionRingSheaf C) ≅ Descent.moduleSheaf C W a.val) :=
  (class_eq_one_iff C W a).trans
    (Descent.sheafIso_iff_cochain C W a.val a.property hcover).symm

def sheafIsoSetoid : Setoid (SheafOfModules (sectionRingSheaf C)) where
  r M N := Nonempty (M ≅ N)
  iseqv := {
    refl M := ⟨Iso.refl M⟩
    symm := fun ⟨e⟩ => ⟨e.symm⟩
    trans := fun ⟨e⟩ ⟨f⟩ => ⟨e ≪≫ f⟩ }

abbrev SheafIsoClass := Quotient (sheafIsoSetoid C)

def toSheafIsoClass : Class C W → SheafIsoClass C :=
  Quotient.lift (fun a => Quotient.mk _ (Descent.moduleSheaf C W a.val)) (by
    intro a b h
    apply Quotient.sound
    exact (class_eq_iff_sheafIso C W a b).mp (Quotient.sound h))

theorem toSheafIsoClass_injective : Function.Injective (toSheafIsoClass C W) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro a b h
  exact (class_eq_iff_sheafIso C W a b).mpr (Quotient.exact h)

end
end Ueda.OrdinaryGluing.Cech
