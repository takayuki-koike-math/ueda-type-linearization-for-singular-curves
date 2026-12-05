module

public import UedaTypeLinearization.Formal.LocallyConstantUnits

/-! Passage from flat cocycles on C to actual formal Picard classes.
The construction respects gauges and arbitrary open refinements. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
set_option Elab.async false
variable {X J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  (C : Set X) (V : J → Set X) (hV : ∀ j, IsOpen (V j))

abbrev flatOpens (j : J) : Opens C := Conormal.centerOpen C (V j) (hV j)

def flatFormalCocycle : Flat.Cocycle (fun j => (Subtype.val : C → X) ⁻¹' V j) →*
    Cech.Cocycle (E := ℂ × ℂ) C (flatOpens C V hV) where
  toFun t := ⟨fun j k => lcFormalUnit C _ (t.val j k), by
    intro j k l p hj hk hl n
    have h := congrArg (fun z : Circle => Ideal.Quotient.mk
      (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (p : X) ^ (n + 1))
      (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X) (z : ℂ)))
      (t.law _ j k l p hj hk hl)
    rw [lcFormalUnit_jet, lcFormalUnit_jet, lcFormalUnit_jet]
    rw [Circle.coe_mul, map_mul, map_mul] at h
    exact h⟩
  map_one' := by apply Subtype.ext; funext j k; exact map_one _
  map_mul' a b := by apply Subtype.ext; funext j k; exact map_mul _ _ _

def flatFormalCochain (u : Flat.Cochain (fun j => (Subtype.val : C → X) ⁻¹' V j)) :
    ∀ j, (SectionRing (E := ℂ × ℂ) C (flatOpens C V hV j))ˣ :=
  fun j => lcFormalUnit C _ (u j)

theorem flatFormalCocycle_boundary (u : Flat.Cochain (fun j => (Subtype.val : C → X) ⁻¹' V j)) :
    flatFormalCocycle C V hV (Flat.coboundary _ u) =
      Cech.boundary C (flatOpens C V hV) (flatFormalCochain C V hV u) := by
  apply Subtype.ext
  funext j k
  change lcFormalUnit C (flatOpens C V hV j ⊓ flatOpens C V hV k)
    ((Flat.coboundary _ u).val j k) =
      Cech.boundaryValues (E := ℂ × ℂ) C (flatOpens C V hV) (flatFormalCochain C V hV u) j k
  unfold Cech.boundaryValues flatFormalCochain
  rw [lcFormalUnit_restrict, lcFormalUnit_restrict]
  rw [← map_inv, ← map_mul]
  apply congrArg (lcFormalUnit C _)
  apply LocallyConstant.ext
  intro p
  exact div_eq_mul_inv _ _

def flatFormalClass : Flat.Class (fun j => (Subtype.val : C → X) ⁻¹' V j) →*
    Cech.Class (E := ℂ × ℂ) C (flatOpens C V hV) :=
  QuotientGroup.map (Flat.gaugeSubgroup _) (Cech.coboundaries (E := ℂ × ℂ) C _) (flatFormalCocycle C V hV)
    (by
      rintro a ⟨u, rfl⟩
      exact ⟨flatFormalCochain C V hV u, (flatFormalCocycle_boundary C V hV u).symm⟩)

variable (hc : C ⊆ ⋃ j, V j)

include hc in
theorem flatOpens_cover (p : C) : ∃ j, p ∈ flatOpens C V hV j := by
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hc p.property)
  exact ⟨j, hj⟩

def flatLineClass : Flat.Class (fun j => (Subtype.val : C → X) ⁻¹' V j) →*
    LineClass.{0} (E := ℂ × ℂ) C :=
  (Cech.toPicardHom (E := ℂ × ℂ) C _ (flatOpens_cover C V hV hc)).comp (flatFormalClass C V hV)

variable (W : K → Set X) (hW : ∀ k, IsOpen (W k)) (hw : C ⊆ ⋃ k, W k)
  (f : K → J) (hf : ∀ k, W k ⊆ V (f k))

def flatFormalRefinement : Descent.Refinement C (flatOpens C V hV) (flatOpens C W hW) where
  source := f
  subordinate k _ hp := hf k hp
  covers := flatOpens_cover C W hW hw

theorem flatFormalCocycle_refinement (t : Flat.Cocycle (fun j => (Subtype.val : C → X) ⁻¹' V j)) :
    flatFormalCocycle C W hW ((Ordinary.PicardTheory.centerRefinement V W f hf).pull _ _ t) =
      (flatFormalRefinement C V hV W hW hw f hf).pullCocycle (flatFormalCocycle C V hV t) := by
  apply Subtype.ext; funext k l
  apply Units.ext; apply Subtype.ext; funext n; apply Subtype.ext; funext p
  rfl

theorem flatLineClass_refinement (t : Flat.Cocycle (fun j => (Subtype.val : C → X) ⁻¹' V j)) :
    flatLineClass C W hW hw (Flat.classOf _ ((Ordinary.PicardTheory.centerRefinement V W f hf).pull _ _ t)) =
      flatLineClass C V hV hc (Flat.classOf _ t) := by
  change Cech.toPicardHom C _ _ (Cech.classOf C _ (flatFormalCocycle C W hW _)) =
    Cech.toPicardHom C _ _ (Cech.classOf C _ (flatFormalCocycle C V hV t))
  rw [flatFormalCocycle_refinement C V hV W hW hw f hf t,
    Cech.toPicardHom_apply, Cech.toPicardHom_apply]
  exact Quotient.sound ⟨((flatFormalRefinement C V hV W hW hw f hf).sheafIso
    (flatFormalCocycle C V hV t).val (flatFormalCocycle C V hV t).property).symm⟩

end
end Ueda.Formal
