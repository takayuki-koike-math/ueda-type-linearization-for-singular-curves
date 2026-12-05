module

public import UedaTypeLinearization.FormalLineClassAssembly

/-! Recover an actual unit cocycle from natural local bases of an arbitrary module sheaf. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option Elab.async false

def frameChange {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (e f : A ≃ₗ[A] M) : Aˣ := rankOneUnit (e.trans f.symm)

theorem frameChange_one {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (e f : A ≃ₗ[A] M) : f (frameChange e f).val = e 1 := f.apply_symm_apply (e 1)

theorem frameChange_apply {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (e f : A ≃ₗ[A] M) (a : A) : f ((frameChange e f).val * a) = e a := by
  have h := rankOne_apply (e.trans f.symm) a
  exact (congrArg f h).symm.trans (f.apply_symm_apply (e a))

theorem frameChange_triangle {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (e f g : A ≃ₗ[A] M) : frameChange e f * frameChange f g = frameChange e g := by
  apply Units.ext
  apply g.injective
  change g ((frameChange e f).val * (frameChange f g).val) = g (frameChange e g).val
  rw [mul_comm, frameChange_apply, frameChange_one, frameChange_one]

variable {E X R : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {C : Set X} {W : R → Opens C}
  {M : SheafOfModules (sectionRingSheaf (E := E) C)}

namespace LocalBasisData
variable (B : LocalBasis C W M)

def changeOn (r s : R) (U : Opens C) (hr : U ≤ W r) (hs : U ≤ W s) :
    (SectionRing (E := E) C U)ˣ := frameChange (B.equiv r U hr) (B.equiv s U hs)

theorem changeOn_restrict (r s : R) {U V : Opens C} (hr : V ≤ W r) (hs : V ≤ W s) (i : U ⟶ V) :
    sectionRingRestriction (E := E) C i (B.changeOn r s V hr hs).val =
      (B.changeOn r s U (i.le.trans hr) (i.le.trans hs)).val := by
  apply (B.equiv s U (i.le.trans hs)).injective
  calc
    B.equiv s U (i.le.trans hs) (sectionRingRestriction (E := E) C i (B.changeOn r s V hr hs).val) =
      M.val.map i.op (B.equiv s V hs (B.changeOn r s V hr hs).val) :=
        (B.natural s hs i _).symm
    _ = M.val.map i.op (B.equiv r V hr 1) := congrArg (M.val.map i.op)
      (frameChange_one (A := SectionRing (E := E) C V) _ _)
    _ = B.equiv r U (i.le.trans hr) 1 := by
      have h : M.val.map i.op (B.equiv r V hr 1) =
          B.equiv r U (i.le.trans hr) (sectionRingRestriction (E := E) C i 1) := B.natural r hr i 1
      exact h.trans (congrArg (B.equiv r U (i.le.trans hr)) (map_one (sectionRingRestriction (E := E) C i)))
    _ = B.equiv s U (i.le.trans hs) (B.changeOn r s U (i.le.trans hr) (i.le.trans hs)).val :=
      (frameChange_one (A := SectionRing (E := E) C U) _ _).symm

def transitions (r s : R) : (SectionRing (E := E) C (W r ⊓ W s))ˣ :=
  B.changeOn r s _ inf_le_left inf_le_right

theorem transitions_restrict (r s : R) (U : Opens C) (hr : U ≤ W r) (hs : U ≤ W s) :
    sectionRingRestriction (E := E) C (homOfLE (show U ≤ W r ⊓ W s from le_inf hr hs))
      (B.transitions r s).val = (B.changeOn r s U hr hs).val :=
  B.changeOn_restrict r s inf_le_left inf_le_right (homOfLE (le_inf hr hs))

theorem transitions_cocycle : Descent.CocycleLaw C W B.transitions := by
  intro r s k p hr hs hk n
  let U : Opens C := (W r ⊓ W s) ⊓ W k
  have hUr : U ≤ W r := inf_le_left.trans inf_le_left
  have hUs : U ≤ W s := inf_le_left.trans inf_le_right
  have hUk : U ≤ W k := inf_le_right
  have h := frameChange_triangle (A := SectionRing (E := E) C U)
    (B.equiv r U hUr) (B.equiv s U hUs) (B.equiv k U hUk)
  have hh := congrArg (fun u : (SectionRing (E := E) C U)ˣ =>
    unitJetAt (E := E) u n ⟨p, ⟨hr, hs⟩, hk⟩) h
  have hrs := congrArg (fun a : SectionRing (E := E) C U => (a.val n).val ⟨p, ⟨hr, hs⟩, hk⟩)
    (B.transitions_restrict r s U hUr hUs)
  have hsk := congrArg (fun a : SectionRing (E := E) C U => (a.val n).val ⟨p, ⟨hr, hs⟩, hk⟩)
    (B.transitions_restrict s k U hUs hUk)
  have hrk := congrArg (fun a : SectionRing (E := E) C U => (a.val n).val ⟨p, ⟨hr, hs⟩, hk⟩)
    (B.transitions_restrict r k U hUr hUk)
  exact (congrArg₂ (· * ·) hrs hsk).trans (hh.trans hrk.symm)

def cocycle : Cech.Cocycle (E := E) C W := ⟨B.transitions, B.transitions_cocycle⟩

end LocalBasisData
end
end Ueda.Formal
