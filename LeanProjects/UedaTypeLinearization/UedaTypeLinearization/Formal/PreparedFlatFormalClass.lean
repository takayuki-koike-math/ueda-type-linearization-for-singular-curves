module

public import UedaTypeLinearization.Formal.DivisorFormalChoice

/-! The flat formal class of a prepared model is the completion of its
ambient flat extension. This comparison uses no quantitative estimates. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option Elab.async false
variable {X J R : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1))

theorem normalCocycle_of_center_flat
    (t : Flat.Cocycle (fun j => (Subtype.val : P.Z → X) ⁻¹' P.V j))
    (he : ∀ j k (p : StalkOverlapPoints P.Z P.V j k),
      (t.val j k ⟨⟨p.val, p.property.1⟩, p.property.2⟩ : ℂ) = P.T j k p 0 0) :
    canonicalNormalCocycle P = flatFormalCocycle P.Z P.V P.hV (t⁻¹) := by
  apply Subtype.ext; funext j k
  apply Units.ext; apply Subtype.ext; funext n; apply Subtype.ext; funext p
  let q := Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) P.Z (p.val : X) ^ (n + 1))
  have hu : flatUnit P j k (overlapPoint P j k p) = circleGerm P.Z p.val (t.val j k p) := by
    apply Units.ext
    exact congrArg (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(p.val : X)} : Set X))
      (he j k (overlapPoint P j k p)).symm
  change q (flatUnit P j k (overlapPoint P j k p))⁻¹.val =
    q (circleGerm P.Z p.val ((t.val j k p)⁻¹)).val
  rw [map_inv, ← hu]

theorem normalLineClass_of_center_flat
    (t : Flat.Cocycle (fun j => (Subtype.val : P.Z → X) ⁻¹' P.V j))
    (he : ∀ j k (p : StalkOverlapPoints P.Z P.V j k),
      (t.val j k ⟨⟨p.val, p.property.1⟩, p.property.2⟩ : ℂ) = P.T j k p 0 0) :
    normalLineClass P = flatLineClass P.Z P.V P.hV P.hZcover (Flat.classOf _ t⁻¹) := by
  unfold normalLineClass canonicalNormalClass
  rw [normalCocycle_of_center_flat P t he]
  exact (Cech.toPicardHom_apply _ _ _ _).symm

theorem normalLineClass_of_ambient_refinement
    (V : R → Set X) (hV : ∀ r, IsOpen (V r)) (hc : P.Z ⊆ ⋃ r, V r)
    (t : Flat.Cocycle V) (f : J → R) (hf : ∀ j, P.V j ⊆ V (f j))
    (he : ∀ j k (p : StalkOverlapPoints P.Z P.V j k),
      P.T j k p 0 0 = t.toComplex V (f j) (f k) p) :
    normalLineClass P = flatLineClass P.Z V hV hc (Flat.classOf _ ((t.onCenter V P.Z)⁻¹)) := by
  let F := Ordinary.PicardTheory.centerRefinement (C := P.Z) V P.V f hf
  let s := F.pull _ _ (t.onCenter V P.Z)
  have hs : ∀ j k (p : StalkOverlapPoints P.Z P.V j k),
      (s.val j k ⟨⟨p.val, p.property.1⟩, p.property.2⟩ : ℂ) = P.T j k p 0 0 := by
    intro j k p
    exact (t.toComplex_on V (f j) (f k) p (hf j p.property.2.1) (hf k p.property.2.2)).symm.trans
      (he j k p).symm
  rw [normalLineClass_of_center_flat P s hs]
  change flatLineClass P.Z P.V P.hV P.hZcover
    (Flat.classOf _ ((F.pull _ _ (t.onCenter V P.Z))⁻¹)) = _
  rw [← map_inv]
  exact flatLineClass_refinement P.Z V hV hc P.V P.hV P.hZcover f hf ((t.onCenter V P.Z)⁻¹)

end
end Ueda.Formal

namespace Ueda.Flat.NeighborhoodCocycleExtension
open Set
open scoped Topology Manifold ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X J R : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  {C : Set X} {V : J → Set X} {t : Flat.Cocycle (fun j => (Subtype.val : C → X) ⁻¹' V j)}
  (H : NeighborhoodCocycleExtension C V t R)

def normalModel : NeighborhoodPresentation C :=
  ⟨R, H.domain, H.isOpen, H.covers, H.transition⁻¹⟩

theorem normalModel_centerClass (P : Ordinary.PicardTheory C) (hV : ∀ j, IsOpen (V j))
    (hc : C ⊆ ⋃ j, V j) :
    H.normalModel.centerClass P = P.flat J V hV hc (classOf _ t⁻¹) := by
  have h := P.flat_refinement V hV hc H.domain H.isOpen H.covers H.source H.subordinate t⁻¹
  change P.flat R H.domain H.isOpen H.covers (H.centerRefinement.pullClass _ _ (classOf _ t⁻¹)) = _ at h
  rw [H.pull_normal_class] at h
  exact h

theorem normalModel_formalClass (hV : ∀ j, IsOpen (V j)) (hc : C ⊆ ⋃ j, V j) :
    H.normalModel.formalClass = Formal.flatLineClass C V hV hc (classOf _ t⁻¹) := by
  have h := Formal.flatLineClass_refinement C V hV hc H.domain H.isOpen H.covers
    H.source H.subordinate t⁻¹
  change Formal.flatLineClass C H.domain H.isOpen H.covers
    (H.centerRefinement.pullClass _ _ (classOf _ t⁻¹)) = _ at h
  rw [H.pull_normal_class] at h
  exact h

end
end Ueda.Flat.NeighborhoodCocycleExtension
