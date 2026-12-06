module
public import UedaTypeLinearization.Background.AnalyticSectionGerms
public import UedaTypeLinearization.Background.SheafLocalGeneration

/-! Finite type of the actual ideal sheaf gives a finite tuple of
holomorphic functions generating the original vanishing ideal at every
point of one neighborhood. No Noetherian or Cartier conclusion is assumed. -/
@[expose] public section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff
namespace Ueda.AnalyticSheaf
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

theorem ideal_finiteType_stalk_generators (D : Opens X) (Z : Set D)
    [(idealSheaf (E := ℂ × ℂ) D Z).IsFiniteType] (p : D) :
    ∃ (U : Opens D), p ∈ U ∧ ∃ (I : Type) (_ : Finite I)
      (s : I → IdealSection (E := ℂ × ℂ) D Z U),
      ∀ q : U, Ideal.span (Set.range (fun i => sectionGerm D U q (idealInclusion D Z U (s i)))) =
        centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) (ambientSubset D Z) (q.val : X) := by
  classical
  let M := idealSheaf (E := ℂ × ℂ) D Z
  obtain ⟨U₀, hp₀, G, hG⟩ := SheafGeneration.exists_generators_on_open M p
  letI := hG
  let K := SheafGeneration.onOpen M U₀
  let U := ambientOpen U₀ ⊤
  let s : G.I → IdealSection (E := ℂ × ℂ) D Z U := fun i => (G.s i).val (op ⊤)
  have hU : U = U₀ := ambientOpen_top U₀
  refine ⟨U, hU.symm ▸ hp₀, G.I, inferInstance, s, ?_⟩
  intro q
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro a ⟨i, rfl⟩
    exact idealSection_germ_mem D Z U q (s i)
  · intro a ha
    obtain ⟨W, hqW, t, ht⟩ := exists_idealSection_germ D Z q.val a ha
    have hq₀ : q.val ∈ U₀ := hU ▸ q.property
    let V := centerOpen (U₀ : Set D) (W : Set D) W.isOpen
    have hVW : ambientOpen U₀ V ≤ W := by
      rintro x ⟨z, hz, rfl⟩; exact hz
    let t' : K.val.obj (op V) := M.val.map (homOfLE hVW).op t
    obtain ⟨T, hTV, hqT, hspan⟩ :=
      SheafGeneration.generatingSections_locally_span K G V t' ⟨q.val, hq₀⟩ hqW
    let A := ambientOpen U₀ T
    have hAU : A ≤ U := Set.image_mono le_top
    have hAW : A ≤ W := (Set.image_mono hTV).trans hVW
    have hqA : q.val ∈ A := ⟨⟨q.val, hq₀⟩, hqT, rfl⟩
    let qA : A := ⟨q.val, hqA⟩
    have heqa : sectionGerm D A qA (idealInclusion D Z A (M.val.map (homOfLE hAW).op t)) = a := by
      rw [idealInclusion_res, sectionGerm_res]
      exact ht
    rw [← heqa]
    apply germ_of_span_mem D Z A qA (fun i => (G.s i).val (op T)) _ ?_
      (M.val.map (homOfLE hAW).op t) ?_
    · intro i
      have hsi : (G.s i).val (op T) = M.val.map (homOfLE hAU).op (s i) := by
        exact ((G.s i).property (homOfLE (show T ≤ ⊤ from le_top)).op).symm
      rw [hsi, idealInclusion_res, sectionGerm_res]
      exact Ideal.subset_span (mem_range_self i)
    · have hspan' : SheafGeneration.res M (Set.image_mono hTV)
        (SheafGeneration.res M hVW t) ∈
          Submodule.span (Section (E := ℂ × ℂ) D univ A)
            (M := IdealSection (E := ℂ × ℂ) D Z A)
            (Set.range (fun i => ((G.s i).val (op T) : IdealSection (E := ℂ × ℂ) D Z A))) := hspan
      simpa only [SheafGeneration.res_comp] using hspan'

theorem ideal_finiteType_function_generators (D : Opens X) (Z : Set D)
    [(idealSheaf (E := ℂ × ℂ) D Z).IsFiniteType] (p : D) :
    ∃ (V : Set X) (hV : IsOpen V), (p : X) ∈ V ∧
      ∃ (n : ℕ) (f : Fin n → X → ℂ)
        (hf : ∀ i, ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ (f i) V),
        ∀ q (hq : q ∈ V),
          Ideal.span (Set.range (fun i => Main.scalarPointGerm V hV (f i) (hf i) q hq)) =
            centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) (ambientSubset D Z) q := by
  classical
  obtain ⟨U, hpU, I, hI, s, hs⟩ := ideal_finiteType_stalk_generators D Z p
  letI := hI
  letI : Fintype I := Fintype.ofFinite I
  let e := (Fintype.equivFin I).symm
  let f : Fin (Fintype.card I) → X → ℂ :=
    fun i => functionOfSection D U (idealInclusion D Z U (s (e i)))
  let hf := fun i => functionOfSection_holomorphic D U (idealInclusion D Z U (s (e i)))
  refine ⟨ambientOpen D U, (ambientOpen D U).isOpen, ⟨p, hpU, rfl⟩,
    Fintype.card I, f, hf, ?_⟩
  rintro x hx
  obtain ⟨q, hq, rfl⟩ := hx
  rw [← hs ⟨q, hq⟩]
  congr 1
  ext a
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨e i, rfl⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨j, rfl⟩ := e.surjective i
    exact ⟨j, rfl⟩

end
end Ueda.AnalyticSheaf
