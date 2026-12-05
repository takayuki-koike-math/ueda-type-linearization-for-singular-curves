module

public import UedaTypeLinearization.FormalCohomologyAssembly

/-! Refinement acts on the actual formal Cech quotient and reflects equality of classes. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Formal.Descent.Refinement
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {E X R S : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {C : Set X} {W : R → Opens C} {V : S → Opens C}
  (F : Refinement C W V)

def pullCocycle : Cech.Cocycle (E := E) C W →* Cech.Cocycle (E := E) C V where
  toFun t := ⟨F.transition t.val, F.transition_cocycle t.val t.property⟩
  map_one' := by
    apply Subtype.ext
    funext r s
    apply Units.ext
    apply Subtype.ext
    funext n
    apply Subtype.ext
    funext p
    rfl
  map_mul' a b := by
    apply Subtype.ext
    funext r s
    apply Units.ext
    apply Subtype.ext
    funext n
    apply Subtype.ext
    funext p
    rfl

def pullZeroCochain (u : ∀ r, (SectionRing (E := E) C (W r))ˣ) (s : S) :
    (SectionRing (E := E) C (V s))ˣ :=
  Units.map (sectionRingRestriction (E := E) C (homOfLE (F.subordinate s))).toMonoidHom
    (u (F.source s))

theorem pull_boundary (u : ∀ r, (SectionRing (E := E) C (W r))ˣ) :
    F.pullCocycle (Cech.boundary C W u) = Cech.boundary C V (F.pullZeroCochain u) := by
  apply Subtype.ext
  funext r s
  apply Units.ext
  apply Subtype.ext
  funext n
  apply Subtype.ext
  funext p
  rfl

theorem pull_coboundaries : Cech.coboundaries (E := E) C W ≤
    (Cech.coboundaries (E := E) C V).comap F.pullCocycle := by
  rintro a ⟨u, rfl⟩
  exact ⟨F.pullZeroCochain u, (F.pull_boundary u).symm⟩

def pullClass : Cech.Class (E := E) C W →* Cech.Class (E := E) C V :=
  QuotientGroup.map (Cech.coboundaries C W) (Cech.coboundaries C V) F.pullCocycle F.pull_coboundaries

theorem pullClass_classOf (a : Cech.Cocycle (E := E) C W) :
    F.pullClass (Cech.classOf C W a) = Cech.classOf C V (F.pullCocycle a) := rfl

theorem pullClass_injective : Function.Injective (F.pullClass (E := E)) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro a b h
  obtain ⟨e⟩ := (Cech.class_eq_iff_sheafIso C V (F.pullCocycle a) (F.pullCocycle b)).mp h
  exact (Cech.class_eq_iff_sheafIso C W a b).mpr
    ⟨F.sheafIso a.val a.property ≪≫ e ≪≫ (F.sheafIso b.val b.property).symm⟩

theorem pullClass_eq_one_iff (x : Cech.Class (E := E) C W) : F.pullClass x = 1 ↔ x = 1 := by
  constructor
  · intro h
    exact F.pullClass_injective (h.trans (map_one F.pullClass).symm)
  · rintro rfl; exact map_one F.pullClass

theorem pullClass_pow_eq_one_iff (x : Cech.Class (E := E) C W) (m : ℕ) :
    F.pullClass x ^ m = 1 ↔ x ^ m = 1 := by
  rw [← map_pow, F.pullClass_eq_one_iff]

theorem pullClass_sheafClass (x : Cech.Class (E := E) C W) :
    Cech.toSheafIsoClass C V (F.pullClass x) = Cech.toSheafIsoClass C W x := by
  refine Quotient.inductionOn x ?_
  intro a
  exact Quotient.sound ⟨(F.sheafIso a.val a.property).symm⟩

end
end Ueda.Formal.Descent.Refinement
