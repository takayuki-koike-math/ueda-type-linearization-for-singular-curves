module

public import UedaTypeLinearization.OrdinaryGluing.LocallyConstantUnits


/-! Passage from flat cocycles on C to actual ordinary Picard classes.
The construction respects gauges and arbitrary open refinements. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.OrdinaryGluing
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option synthInstance.maxHeartbeats 200000
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
set_option Elab.async false
variable {X J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  (C : Set X) (V : J → Set X) (hV : ∀ j, IsOpen (V j))

abbrev flatOpens (j : J) : Opens C := Conormal.centerOpen C (V j) (hV j)

def flatOrdinaryCocycle : Flat.Cocycle (fun j => (Subtype.val : C → X) ⁻¹' V j) →*
    Cech.Cocycle C (flatOpens C V hV) where
  toFun t := ⟨fun j k => lcUnit C _ (t.val j k), by
    intro j k l p hj hk hl
    have h := congrArg (fun z : Circle => Ideal.Quotient.mk
      (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (p : X))
      (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X) (z : ℂ)))
      (t.law _ j k l p hj hk hl)
    rw [lcUnit_value, lcUnit_value, lcUnit_value]
    rw [Circle.coe_mul, map_mul, map_mul] at h
    exact h⟩
  map_one' := by apply Subtype.ext; funext j k; exact map_one _
  map_mul' a b := by apply Subtype.ext; funext j k; exact map_mul _ _ _

def flatOrdinaryCochain (u : Flat.Cochain (fun j => (Subtype.val : C → X) ⁻¹' V j)) :
    ∀ j, (SectionRing C (flatOpens C V hV j))ˣ :=
  fun j => lcUnit C _ (u j)

theorem flatOrdinaryCocycle_boundary (u : Flat.Cochain (fun j => (Subtype.val : C → X) ⁻¹' V j)) :
    flatOrdinaryCocycle C V hV (Flat.coboundary _ u) =
      Cech.boundary C (flatOpens C V hV) (flatOrdinaryCochain C V hV u) := by
  apply Subtype.ext
  funext j k
  change lcUnit C (flatOpens C V hV j ⊓ flatOpens C V hV k)
    ((Flat.coboundary _ u).val j k) =
      Cech.boundaryValues C (flatOpens C V hV) (flatOrdinaryCochain C V hV u) j k
  unfold Cech.boundaryValues flatOrdinaryCochain
  rw [lcUnit_restrict, lcUnit_restrict]
  rw [← map_inv, ← map_mul]
  apply congrArg (lcUnit C _)
  apply LocallyConstant.ext
  intro p
  exact div_eq_mul_inv _ _

def flatOrdinaryClass : Flat.Class (fun j => (Subtype.val : C → X) ⁻¹' V j) →*
    Cech.Class C (flatOpens C V hV) :=
  QuotientGroup.map (Flat.gaugeSubgroup _) (Cech.coboundaries C _) (flatOrdinaryCocycle C V hV)
    (by
      rintro a ⟨u, rfl⟩
      exact ⟨flatOrdinaryCochain C V hV u, (flatOrdinaryCocycle_boundary C V hV u).symm⟩)

variable (hc : C ⊆ ⋃ j, V j)

include hc in
theorem flatOpens_cover (p : C) : ∃ j, p ∈ flatOpens C V hV j := by
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hc p.property)
  exact ⟨j, hj⟩

def flatLineClass : Flat.Class (fun j => (Subtype.val : C → X) ⁻¹' V j) →*
    LineClass C :=
  (Cech.toPicardHom C _ (flatOpens_cover C V hV hc)).comp (flatOrdinaryClass C V hV)

variable (W : K → Set X) (hW : ∀ k, IsOpen (W k)) (hw : C ⊆ ⋃ k, W k)
  (f : K → J) (hf : ∀ k, W k ⊆ V (f k))

def flatOrdinaryRefinement : Descent.Refinement C (flatOpens C V hV) (flatOpens C W hW) where
  source := f
  subordinate k _ hp := hf k hp
  covers := flatOpens_cover C W hW hw

theorem flatOrdinaryCocycle_refinement (t : Flat.Cocycle (fun j => (Subtype.val : C → X) ⁻¹' V j)) :
    flatOrdinaryCocycle C W hW ((Ordinary.PicardTheory.centerRefinement V W f hf).pull _ _ t) =
      (flatOrdinaryRefinement C V hV W hW hw f hf).pullCocycle (flatOrdinaryCocycle C V hV t) := by
  apply Subtype.ext; funext k l
  apply Units.ext; apply Subtype.ext; funext p
  rfl

theorem flatLineClass_refinement (t : Flat.Cocycle (fun j => (Subtype.val : C → X) ⁻¹' V j)) :
    flatLineClass C W hW hw (Flat.classOf _ ((Ordinary.PicardTheory.centerRefinement V W f hf).pull _ _ t)) =
      flatLineClass C V hV hc (Flat.classOf _ t) := by
  change Cech.toPicardHom C _ _ (Cech.classOf C _ (flatOrdinaryCocycle C W hW _)) =
    Cech.toPicardHom C _ _ (Cech.classOf C _ (flatOrdinaryCocycle C V hV t))
  rw [flatOrdinaryCocycle_refinement C V hV W hW hw f hf t,
    Cech.toPicardHom_apply, Cech.toPicardHom_apply]
  exact Quotient.sound ⟨((flatOrdinaryRefinement C V hV W hW hw f hf).sheafIso
    (flatOrdinaryCocycle C V hV t).val (flatOrdinaryCocycle C V hV t).property).symm⟩

end
end Ueda.OrdinaryGluing
