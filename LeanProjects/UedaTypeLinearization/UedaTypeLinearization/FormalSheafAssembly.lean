module

public import UedaTypeLinearization.Formal.DescentSheaf

/-! The canonical formal Cartier/normal comparison as a genuine module-sheaf isomorphism. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {X J R : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1)} {hthin : interior P.Z = ∅}

namespace BundleTrivialization
variable (H : BundleTrivialization P hthin R)

def formalSheaf : SheafOfModules (sectionRingSheaf (E := ℂ × ℂ) P.Z) :=
  Descent.moduleSheaf P.Z H.formalOpen H.descentTransition

def formalSheafIso : SheafOfModules.unit (sectionRingSheaf (E := ℂ × ℂ) P.Z) ≅ H.formalSheaf :=
  Descent.moduleSheafIso P.Z H.formalOpen H.descentTransition
    (fun p => H.formalOpen_covers ⟨p, trivial⟩) H.descentCoefficient H.descentEquation

theorem formalSheafIso_formula (U : Opens P.Z) (a : SectionRing (E := ℂ × ℂ) P.Z U) (r : R) :
    ((H.formalSheafIso.hom.val.app (op U)) a).val r =
      (Descent.unitsOn P.Z H.formalOpen H.descentCoefficient U r).inv *
        sectionRingRestriction (E := ℂ × ℂ) P.Z
          (homOfLE (show U ⊓ H.formalOpen r ≤ U from inf_le_left)) a := rfl

end BundleTrivialization

def ModuleTrivialization.formalSheafIso (H : ModuleTrivialization P hthin R) :=
  H.toBundleTrivialization.formalSheafIso

end
end Ueda.Formal
