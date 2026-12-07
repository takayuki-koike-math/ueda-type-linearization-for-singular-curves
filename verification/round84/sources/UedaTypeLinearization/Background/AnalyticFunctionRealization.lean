module
public import UedaTypeLinearization.Background.AnalyticFunctionSheaves
public import UedaTypeLinearization.CoverConstruction.ScalarFunctionRealization

/-! Comparison with the original function model: global sections of O_D
are holomorphic functions on the same D; locally ambient-holomorphic
functions on a closed Z ⊆ D give sections of the restriction sheaf. -/
@[expose] public section
open Set Filter TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.AnalyticSheaf
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

def ambientOpen (D : Opens X) (U : Opens D) : Opens X :=
  ⟨Subtype.val '' (U : Set D), D.isOpen.isOpenMap_subtypeVal _ U.isOpen⟩

@[simp] theorem ambientOpen_top (D : Opens X) : ambientOpen D ⊤ = D := by
  ext x
  simp [ambientOpen]

@[simp] theorem mem_ambientOpen (D : Opens X) (U : Opens D) (p : D) :
    (p : X) ∈ ambientOpen D U ↔ p ∈ U := by
  simp [ambientOpen]

def functionOfSection (D : Opens X) (U : Opens D) (s : Section (E := E) D univ U) : X → ℂ :=
  fun x => if hx : x ∈ D then
    if hu : (⟨x, hx⟩ : D) ∈ U then s.val ⟨⟨x, hx⟩, hu⟩ ⟨mem_univ _⟩ else 0
    else 0

@[simp] theorem functionOfSection_at (D : Opens X) (U : Opens D)
    (s : Section (E := E) D univ U) (p : U) :
    functionOfSection D U s (p.val : X) = s.val p ⟨mem_univ _⟩ := by
  simp only [functionOfSection, dite_eq_left p.val.property, dite_eq_left p.property]

theorem functionOfSection_holomorphic (D : Opens X) (U : Opens D)
    (s : Section (E := E) D univ U) :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (functionOfSection D U s) (ambientOpen D U) := by
  rintro x ⟨p, hp, rfl⟩
  obtain ⟨V, hpV, i, A, hA⟩ := s.property ⟨p, hp⟩
  apply ((A.holomorphic.contMDiffAt (A.isOpen.mem_nhds (A.contains ⟨p, hpV⟩))).congr_of_eventuallyEq
    ?_).contMDiffWithinAt
  filter_upwards [(ambientOpen D V).isOpen.mem_nhds ⟨p, hpV, rfl⟩] with y hy
  obtain ⟨q, hq, rfl⟩ := hy
  rw [functionOfSection_at D U s ⟨q, i.le hq⟩]
  exact (congrFun (congrFun hA ⟨q, hq⟩) ⟨mem_univ _⟩).symm

def sectionOfFunction (D : Opens X) (U : Opens D) (f : X → ℂ)
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f (ambientOpen D U)) :
    Section (E := E) D univ U :=
  ofRepresentative univ {
    domain := ambientOpen D U
    isOpen := (ambientOpen D U).isOpen
    contains p := ⟨p.val, p.property, rfl⟩
    func := f
    holomorphic := hf }

theorem sectionOfFunction_spec (D : Opens X) (U : Opens D) (f : X → ℂ)
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f (ambientOpen D U)) (p : U) :
    (sectionOfFunction D U f hf).val p ⟨mem_univ _⟩ = f p.val := rfl

def ambientSubset (D : Opens X) (Z : Set D) : Set X := Subtype.val '' Z

theorem exists_subsetSection (D : Opens X) (Z : Set D) (hZ : IsClosed Z)
    (f : X → ℂ) (hf : LocallyHolomorphicOnSubset 𝓘(ℂ, E) (ambientSubset D Z) f) :
    ∃ t : Section (E := E) D Z ⊤, ∀ p : D, ∀ hp : p ∈ Z, t.val ⟨p, mem_univ _⟩ ⟨hp⟩ = f p := by
  let t : ∀ p : (⊤ : Opens D), Fibre D Z p.val := fun p _ => f p.val
  have ht : (localPredicate (E := E) D Z).pred t := by
    intro p
    by_cases hpZ : p.val ∈ Z
    · obtain ⟨W, hW, hpW, g, hg, he⟩ := hf p.val ⟨p.val, hpZ, rfl⟩
      let V := centerOpen (D : Set X) W hW
      let A : Representative (E := E) D V := ⟨W, hW, fun q => q.property, g, hg⟩
      refine ⟨V, hpW, homOfLE le_top, A, ?_⟩
      funext q hqZ
      exact he ⟨⟨q.val, hqZ.down, rfl⟩, q.property⟩
    · let V : Opens D := ⟨Zᶜ, hZ.isOpen_compl⟩
      refine ⟨V, hpZ, homOfLE le_top,
        Conormal.ScalarRepresentative.const (E := E) (D : Set X) V 0, ?_⟩
      funext q hqZ
      exact (q.property hqZ.down).elim
  exact ⟨⟨t, ht⟩, fun _ _ => rfl⟩

theorem global_extension_of_restriction_surjective (D : Opens X) (Z : Set D) (hZ : IsClosed Z)
    (hsurj : Function.Surjective (toSubset (E := E) D Z ⊤))
    (f : X → ℂ) (hf : LocallyHolomorphicOnSubset 𝓘(ℂ, E) (ambientSubset D Z) f) :
    ∃ F : X → ℂ, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ F D ∧ EqOn F f (ambientSubset D Z) := by
  obtain ⟨t, ht⟩ := exists_subsetSection D Z hZ f hf
  obtain ⟨s, hs⟩ := hsurj t
  refine ⟨functionOfSection D ⊤ s, ?_, ?_⟩
  · simpa only [ambientOpen_top] using functionOfSection_holomorphic D ⊤ s
  · rintro x ⟨p, hp, rfl⟩
    rw [functionOfSection_at D ⊤ s ⟨p, mem_univ _⟩]
    exact (congrFun (congrFun (congrArg Subtype.val hs) ⟨p, mem_univ _⟩) ⟨hp⟩).trans (ht p hp)

end
end Ueda.AnalyticSheaf
