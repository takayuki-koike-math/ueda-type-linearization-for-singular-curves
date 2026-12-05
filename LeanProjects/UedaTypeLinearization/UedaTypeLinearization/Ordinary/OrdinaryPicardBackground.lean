module

public import UedaTypeLinearization.Ordinary.UnitarySheafTriviality

/-! BG-017: ordinary line-bundle classification, tensor product and unitary
cocycle gluing. Explicit classical input, not a global axiom.
ANNS II.3.103--104, III.2.58, III.2.123; the Picard tensor operation is
specified by its sheaf-bilinear universal property. No compact rigidity,
injectivity, torsion reflection, distance estimate or Ueda conclusion is
included here. In particular all full ambient overlaps retain LC functions. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Ordinary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option Elab.async false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] (C : Set X)

/-- Standard ordinary Picard construction on the actual rank-one sheaf
isomorphism quotient. These are the classical classification properties;
the analytic injectivity statement is deliberately not a field. -/
structure PicardTheory where
  [group : CommGroup (PicardClass C)]
  unit : classOf C (unitLine C) = 1
  tensor : ∀ x y : PicardClass C, TensorRepresents C x y (x * y)
  flat : ∀ (Λ : Type) (V : Λ → Set X) (hV : ∀ a, IsOpen (V a)) (hc : C ⊆ ⋃ a, V a),
    Flat.Class (fun a => (Subtype.val : C → X) ⁻¹' V a) →* PicardClass C
  flat_represents : ∀ (Λ : Type) (V : Λ → Set X) (hV : ∀ a, IsOpen (V a))
    (M : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (T : Conormal.UnitarySheafPresentation C V hV M),
    flat Λ V hV T.covers (Flat.classOf _ T.transition) = T.picardClass
  flat_exists : ∀ (Λ : Type) (V : Λ → Set X) (hV : ∀ a, IsOpen (V a)) (hc : C ⊆ ⋃ a, V a)
    (t : Flat.Cocycle (fun a => (Subtype.val : C → X) ⁻¹' V a)),
    ∃ (M : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
      (T : Conormal.UnitarySheafPresentation C V hV M), T.transition = t
  unitary : Subgroup (PicardClass C)
  mem_unitary : ∀ L : PicardClass C,
    L ∈ unitary ↔ Conormal.IsUnitaryFlatClass C (forgetClass C L)

namespace PicardTheory
variable {C} (P : PicardTheory C)
variable {Λ : Type} (V : Λ → Set X) (hV : ∀ a, IsOpen (V a)) (hc : C ⊆ ⋃ a, V a)

theorem flat_mem_unitary (x : Flat.Class (fun a => (Subtype.val : C → X) ⁻¹' V a)) :
    P.flat Λ V hV hc x ∈ P.unitary := by
  refine Quotient.inductionOn x ?_
  intro t
  obtain ⟨M, T, rfl⟩ := P.flat_exists Λ V hV hc t
  apply (P.mem_unitary _).mpr
  exact (congrArg (fun L => Conormal.IsUnitaryFlatClass C (forgetClass C L))
    (P.flat_represents Λ V hV M T)).mpr ⟨Λ, V, hV, M, ⟨T⟩, rfl⟩

/-- P(C), the actual subgroup of unitary flat ordinary Picard classes. -/
abbrev UnitaryClass := P.unitary

def toUnitary : Flat.Class (fun a => (Subtype.val : C → X) ⁻¹' V a) →* P.UnitaryClass := by
  letI := P.group
  exact (P.flat Λ V hV hc).codRestrict P.unitary (P.flat_mem_unitary V hV hc)

theorem unitary_iff_presentation (L : PicardClass C) : L ∈ P.unitary ↔
    ∃ (R : Type) (W : R → Set X) (hW : ∀ r, IsOpen (W r))
      (M : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
      (T : Conormal.UnitarySheafPresentation C W hW M), T.picardClass = L := by
  rw [P.mem_unitary]
  constructor
  · rintro ⟨R, W, hW, M, ⟨T⟩, he⟩
    exact ⟨R, W, hW, M, T, (forgetClass_injective C) he⟩
  · rintro ⟨R, W, hW, M, T, rfl⟩
    exact ⟨R, W, hW, M, ⟨T⟩, rfl⟩

end PicardTheory
end
end Ueda.Ordinary

namespace Ueda.Background
open Set
open scoped Topology Manifold ContDiff
variable (X : Type) [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

/-- BG-017, ordinary Picard classification and LC unitary cocycle gluing.
Only standard sheaf/line-bundle algebra. All analytic core inputs remain
separate and all transfer/injectivity results are proved downstream. -/
def OrdinaryLineBundleClassification : Prop :=
  ∀ C : Set X, Geometry.ReducedAnalyticCurve C → Nonempty (Ordinary.PicardTheory C)

end Ueda.Background
