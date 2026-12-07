module

public import UedaTypeLinearization.OrdinaryGluing.LocalSheafFrames


/-! Recover an actual unit cocycle from natural local bases of an arbitrary module sheaf. -/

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
  {C : Set X} {W : R → Opens C}
  {M : SheafOfModules (sectionRingSheaf C)}

namespace LocalBasisData
variable (B : LocalBasis C W M)

def changeOn (r s : R) (U : Opens C) (hr : U ≤ W r) (hs : U ≤ W s) :
    (SectionRing C U)ˣ := Formal.frameChange (B.equiv r U hr) (B.equiv s U hs)

theorem changeOn_restrict (r s : R) {U V : Opens C} (hr : V ≤ W r) (hs : V ≤ W s) (i : U ⟶ V) :
    sectionRingRestriction C i ((Ueda.OrdinaryGluing.LocalBasisData.changeOn B) r s V hr hs).val =
      ((Ueda.OrdinaryGluing.LocalBasisData.changeOn B) r s U (i.le.trans hr) (i.le.trans hs)).val := by
  apply (B.equiv s U (i.le.trans hs)).injective
  calc
    B.equiv s U (i.le.trans hs) (sectionRingRestriction C i ((Ueda.OrdinaryGluing.LocalBasisData.changeOn B) r s V hr hs).val) =
      M.val.map i.op (B.equiv s V hs ((Ueda.OrdinaryGluing.LocalBasisData.changeOn B) r s V hr hs).val) :=
        (B.natural s hs i _).symm
    _ = M.val.map i.op (B.equiv r V hr 1) := congrArg (M.val.map i.op)
      (Formal.frameChange_one (A := SectionRing C V) _ _)
    _ = B.equiv r U (i.le.trans hr) 1 := by
      have h : M.val.map i.op (B.equiv r V hr 1) =
          B.equiv r U (i.le.trans hr) (sectionRingRestriction C i 1) := B.natural r hr i 1
      exact h.trans (congrArg (B.equiv r U (i.le.trans hr)) (map_one (sectionRingRestriction C i)))
    _ = B.equiv s U (i.le.trans hs) ((Ueda.OrdinaryGluing.LocalBasisData.changeOn B) r s U (i.le.trans hr) (i.le.trans hs)).val :=
      (Formal.frameChange_one (A := SectionRing C U) _ _).symm

def transitions (r s : R) : (SectionRing C (W r ⊓ W s))ˣ :=
  (Ueda.OrdinaryGluing.LocalBasisData.changeOn B) r s _ inf_le_left inf_le_right

theorem transitions_restrict (r s : R) (U : Opens C) (hr : U ≤ W r) (hs : U ≤ W s) :
    sectionRingRestriction C (homOfLE (show U ≤ W r ⊓ W s from le_inf hr hs))
      ((Ueda.OrdinaryGluing.LocalBasisData.transitions B) r s).val = ((Ueda.OrdinaryGluing.LocalBasisData.changeOn B) r s U hr hs).val :=
  (Ueda.OrdinaryGluing.LocalBasisData.changeOn_restrict B) r s inf_le_left inf_le_right (homOfLE (le_inf hr hs))

theorem transitions_cocycle : Descent.CocycleLaw C W (Ueda.OrdinaryGluing.LocalBasisData.transitions B) := by
  intro r s k p hr hs hk
  let U : Opens C := (W r ⊓ W s) ⊓ W k
  have hUr : U ≤ W r := inf_le_left.trans inf_le_left
  have hUs : U ≤ W s := inf_le_left.trans inf_le_right
  have hUk : U ≤ W k := inf_le_right
  have h := Formal.frameChange_triangle (A := SectionRing C U)
    (B.equiv r U hUr) (B.equiv s U hUs) (B.equiv k U hUk)
  have hh := congrArg (fun u : (SectionRing C U)ˣ =>
    unitAt u ⟨p, ⟨hr, hs⟩, hk⟩) h
  have hrs := congrArg (fun a : SectionRing C U => a.val ⟨p, ⟨hr, hs⟩, hk⟩)
    ((Ueda.OrdinaryGluing.LocalBasisData.transitions_restrict B) r s U hUr hUs)
  have hsk := congrArg (fun a : SectionRing C U => a.val ⟨p, ⟨hr, hs⟩, hk⟩)
    ((Ueda.OrdinaryGluing.LocalBasisData.transitions_restrict B) s k U hUs hUk)
  have hrk := congrArg (fun a : SectionRing C U => a.val ⟨p, ⟨hr, hs⟩, hk⟩)
    ((Ueda.OrdinaryGluing.LocalBasisData.transitions_restrict B) r k U hUr hUk)
  exact (congrArg₂ (· * ·) hrs hsk).trans (hh.trans hrk.symm)

def cocycle : Cech.Cocycle C W := ⟨(Ueda.OrdinaryGluing.LocalBasisData.transitions B), (Ueda.OrdinaryGluing.LocalBasisData.transitions_cocycle B)⟩

end LocalBasisData
end
end Ueda.OrdinaryGluing
