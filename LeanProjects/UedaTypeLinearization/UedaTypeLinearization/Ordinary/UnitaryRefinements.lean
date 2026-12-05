module

public import UedaTypeLinearization.OrdinaryPicardMainAssembly

/-! Refinement of actual unitary sheaf frames and the canonical Picard map. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option Elab.async false
variable {X J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  {C : Set X} {V : J → Set X} {hV : ∀ j, IsOpen (V j)}

namespace Conormal.UnitarySheafPresentation
variable {M : SheafOfModules.{0} (scalarRingSheaf (E := ℂ × ℂ) C)}
  (T : UnitarySheafPresentation C V hV M)

theorem basis_restrict_one (j : J) {U Z : Opens C} (hZ : Z ≤ centerOpen C (V j) (hV j))
    (i : U ⟶ Z) :
    M.val.map i.op (T.basis.equiv j Z hZ 1) = T.basis.equiv j U (i.le.trans hZ) 1 :=
  (T.basis.natural j hZ i 1).trans (congrArg (T.basis.equiv j U (i.le.trans hZ)) (map_one _))

variable (W : K → Set X) (hW : ∀ k, IsOpen (W k)) (hc : C ⊆ ⋃ k, W k)
  (f : K → J) (hf : ∀ k, W k ⊆ V (f k))

def refined : UnitarySheafPresentation C W hW M where
  covers := hc
  basis := {
    equiv k U hU := T.basis.equiv (f k) U (fun p hp => hf k (hU hp))
    natural k U Z hZ i a := T.basis.natural (f k) (fun p hp => hf k (hZ hp)) i a }
  transition := (show Flat.Refinement (fun j => (Subtype.val : C → X) ⁻¹' V j)
      (fun k => (Subtype.val : C → X) ⁻¹' W k) from
    ⟨id, continuous_id, f, fun k _ hp => hf k hp⟩).pull _ _ T.transition
  change k l := by
    let U := centerOpen C (W k) (hW k) ⊓ centerOpen C (W l) (hW l)
    let Z := centerOpen C (V (f k)) (hV (f k)) ⊓ centerOpen C (V (f l)) (hV (f l))
    let i : U ⟶ Z := homOfLE (fun p hp => ⟨hf k hp.1, hf l hp.2⟩)
    obtain ⟨c, hc, he⟩ := T.change (f k) (f l)
    refine ⟨scalarRestriction C i c, ?_, ?_⟩
    · intro p
      exact (hc ⟨p.val, i.le p.property⟩).trans (by
        congr 2
        rw [T.transition.toComplex_on _ (f k) (f l) p.val (hf k p.property.1) (hf l p.property.2)]
        rw [Flat.Cocycle.toComplex_on _ _ k l p.val p.property.1 p.property.2]
        rfl)
    · have he' := congrArg (M.val.map i.op) he
      simp only [moduleSectionSMul, map_smul] at he'
      rw [T.basis_restrict_one, T.basis_restrict_one,
        T.basis_restrict_one, T.basis_restrict_one] at he'
      dsimp only [moduleSectionSMul]
      rw [T.basis_restrict_one, T.basis_restrict_one]
      exact he'

theorem refined_picardClass : (T.refined W hW hc f hf).picardClass = T.picardClass :=
  (Ordinary.class_eq_iff_iso C _ _).mpr ⟨Iso.refl _⟩

end Conormal.UnitarySheafPresentation

namespace Ordinary.PicardTheory
variable (P : PicardTheory C) (V : J → Set X) (hV : ∀ j, IsOpen (V j))
  (hv : C ⊆ ⋃ j, V j) (W : K → Set X) (hW : ∀ k, IsOpen (W k))
  (hw : C ⊆ ⋃ k, W k) (f : K → J) (hf : ∀ k, W k ⊆ V (f k))

def centerRefinement : Flat.Refinement (fun j => (Subtype.val : C → X) ⁻¹' V j)
    (fun k => (Subtype.val : C → X) ⁻¹' W k) :=
  ⟨id, continuous_id, f, fun k _ hp => hf k hp⟩

theorem flat_refinement (t : Flat.Cocycle (fun j => (Subtype.val : C → X) ⁻¹' V j)) :
    P.flat K W hW hw (Flat.classOf _ ((centerRefinement V W f hf).pull _ _ t)) =
      P.flat J V hV hv (Flat.classOf _ t) := by
  obtain ⟨M, T, rfl⟩ := P.flat_exists J V hV hv t
  exact (P.flat_represents K W hW M (T.refined W hW hw f hf)).trans
    ((T.refined_picardClass W hW hw f hf).trans (P.flat_represents J V hV M T).symm)

end Ordinary.PicardTheory
end
end Ueda
