module

public import UedaTypeLinearization.Formal.RankOneUnits

/-! The canonical comparison equation as equality of actual units on
whole formal-open overlaps, equivalent to all quotient-level equations. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
variable {X J R : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1))
  (domain : R → Set X) (hW : ∀ r, IsOpen (domain r))

def refinedOverlapOpen (r s : R) : Opens P.Z :=
  Conormal.centerOpen P.Z (domain r ∩ domain s) ((hW r).inter (hW s))

def overlapLeft (r s : R) :
    refinedOverlapOpen P domain hW r s ⟶ Conormal.centerOpen P.Z (domain r) (hW r) :=
  homOfLE (fun _ hx => hx.1)

def overlapRight (r s : R) :
    refinedOverlapOpen P domain hW r s ⟶ Conormal.centerOpen P.Z (domain s) (hW s) :=
  homOfLE (fun _ hx => hx.2)

def overlapOriginal (source : R → J) (subordinate : ∀ r, domain r ⊆ P.V (source r)) (r s : R) :
    refinedOverlapOpen P domain hW r s ⟶ overlapOpen P (source r) (source s) :=
  homOfLE (fun _ hx => ⟨subordinate r hx.1, subordinate s hx.2⟩)

def comparisonOnRefinement (hthin : interior P.Z = ∅)
    (source : R → J) (subordinate : ∀ r, domain r ⊆ P.V (source r)) (r s : R) :
    (Completion (E := ℂ × ℂ) P.Z (refinedOverlapOpen P domain hW r s))ˣ :=
  Units.map (completionRestriction (E := ℂ × ℂ) P.Z (overlapOriginal P domain hW source subordinate r s)).toMonoidHom
    (comparisonTransition P hthin (source r) (source s))

def leftCoefficient
    (coefficient : ∀ r, (Completion (E := ℂ × ℂ) P.Z (Conormal.centerOpen P.Z (domain r) (hW r)))ˣ)
    (r s : R) : (Completion (E := ℂ × ℂ) P.Z (refinedOverlapOpen P domain hW r s))ˣ :=
  Units.map (completionRestriction (E := ℂ × ℂ) P.Z (overlapLeft P domain hW r s)).toMonoidHom (coefficient r)

def rightCoefficient
    (coefficient : ∀ r, (Completion (E := ℂ × ℂ) P.Z (Conormal.centerOpen P.Z (domain r) (hW r)))ˣ)
    (r s : R) : (Completion (E := ℂ × ℂ) P.Z (refinedOverlapOpen P domain hW r s))ˣ :=
  Units.map (completionRestriction (E := ℂ × ℂ) P.Z (overlapRight P domain hW r s)).toMonoidHom (coefficient s)

def SectionBundleEquations (hthin : interior P.Z = ∅)
    (source : R → J) (subordinate : ∀ r, domain r ⊆ P.V (source r))
    (coefficient : ∀ r, (Completion (E := ℂ × ℂ) P.Z (Conormal.centerOpen P.Z (domain r) (hW r)))ˣ) :
    Prop := ∀ r s,
      leftCoefficient P domain hW coefficient r s =
        comparisonOnRefinement P domain hW hthin source subordinate r s *
          rightCoefficient P domain hW coefficient r s

theorem sectionBundleEquations_iff (hthin : interior P.Z = ∅)
    (source : R → J) (subordinate : ∀ r, domain r ⊆ P.V (source r))
    (coefficient : ∀ r, (Completion (E := ℂ × ℂ) P.Z (Conormal.centerOpen P.Z (domain r) (hW r)))ˣ) :
    SectionBundleEquations P domain hW hthin source subordinate coefficient ↔
      BundleEquations P hthin domain hW source subordinate coefficient := by
  constructor
  · intro H n r s p
    let q : refinedOverlapOpen P domain hW r s := ⟨⟨p.val, p.property.1⟩, p.property.2⟩
    exact congrArg (fun u => unitJetAt u n q) (H r s)
  · intro H r s
    apply Units.ext
    apply Subtype.ext
    funext n
    apply Subtype.ext
    funext p
    exact H n r s ⟨p.val.val, p.val.property, p.property⟩

end
end Ueda.Formal
