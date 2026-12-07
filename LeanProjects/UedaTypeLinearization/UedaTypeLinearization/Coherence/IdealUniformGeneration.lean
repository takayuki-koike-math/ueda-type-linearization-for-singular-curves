module
public import UedaTypeLinearization.Coherence.OpenGeneration
public import UedaTypeLinearization.Coherence.DefiningEquationAllPoints
public import UedaTypeLinearization.Background.AnalyticSectionGerms

/-! Uniform generators of full vanishing stalk ideals generate the actual ideal sheaf. -/
@[expose] public section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff
namespace Ueda.AnalyticSheaf
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]
variable (D : Opens X) (Z : Set D) (U : Opens D)
open SiteSections

theorem ideal_generator_locally_span
    (s : IdealSection (E := ℂ × ℂ) D Z U)
    (hgen : ∀ q : U, Ideal.span {sectionGerm D U q (idealInclusion D Z U s)} =
      centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) (ambientSubset D Z) (q.val : X))
    (W : Over U) (t : IdealSection (E := ℂ × ℂ) D Z W.left) (q : D) (hq : q ∈ W.left) :
    ∃ (T : Over U) (j : T ⟶ W), q ∈ T.left ∧
      SiteSections.res (idealSheaf D Z) j.left t ∈
        Submodule.span ((structureSheaf (E := ℂ × ℂ) D).obj.obj (op T.left))
          (Set.range (fun _ : PUnit => SiteSections.res (idealSheaf D Z) T.hom s)) := by
  let V := ambientOpen D W.left
  let g := functionOfSection D U (idealInclusion D Z U s)
  let f := functionOfSection D W.left (idealInclusion D Z W.left t)
  have hVU : (V : Set X) ⊆ ambientOpen D U := by
    rintro x ⟨r, hr, rfl⟩
    exact ⟨r, W.hom.le hr, rfl⟩
  have hg := (functionOfSection_holomorphic D U (idealInclusion D Z U s)).mono hVU
  have hf := functionOfSection_holomorphic D W.left (idealInclusion D Z W.left t)
  have hqV : (q : X) ∈ V := ⟨q, hq, rfl⟩
  have hgenV : Ideal.span {Main.scalarPointGerm V V.isOpen g hg (q : X) hqV} =
      centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) (ambientSubset D Z) (q : X) := by
    rw [Main.scalarPointGerm_restrict (ambientOpen D U) V (ambientOpen D U).isOpen V.isOpen
      hVU g (functionOfSection_holomorphic D U _) (q : X) hqV]
    exact hgen ⟨q, W.hom.le hq⟩
  obtain ⟨B, a, hB, hqB, hBV, ha, he⟩ := exists_local_factor_of_center_power
    (ambientSubset D Z) V V.isOpen g f hg hf (q : X) hqV hgenV 1
    (by
      rw [pow_one]
      have heq : Main.scalarPointGerm V V.isOpen f hf (q : X) hqV =
          sectionGerm D W.left ⟨q, hq⟩ (idealInclusion D Z W.left t) := by
        apply Subtype.ext
        rfl
      rw [heq]
      exact idealSection_germ_mem D Z W.left ⟨q, hq⟩ t)
  let Topen : Opens D := W.left ⊓ ⟨Subtype.val ⁻¹' B, hB.preimage continuous_subtypeVal⟩
  let T : Over U := Over.mk (homOfLE (show Topen ≤ U from inf_le_left.trans W.hom.le))
  let j : T ⟶ W := Over.homMk (homOfLE inf_le_left)
  let aS : Section (E := ℂ × ℂ) D univ T.left := sectionOfFunction D T.left a
    (ha.mono (by rintro x ⟨r, hr, rfl⟩; exact hr.2))
  refine ⟨T, j, ⟨hq, hqB⟩, ?_⟩
  have hs : SiteSections.res (idealSheaf D Z) T.hom s ∈
      Submodule.span ((structureSheaf (E := ℂ × ℂ) D).obj.obj (op T.left))
        (Set.range (fun _ : PUnit => SiteSections.res (idealSheaf D Z) T.hom s)) :=
    Submodule.subset_span ⟨PUnit.unit, rfl⟩
  have hlin : SiteSections.res (idealSheaf D Z) j.left t =
      aS • SiteSections.res (idealSheaf D Z) T.hom s := by
    apply SiteSections.kernelInclusion_injective (restrictionMorphism D Z) T.left
    change idealInclusion D Z T.left _ = idealInclusion D Z T.left _
    rw [map_smul]
    erw [idealInclusion_res D Z j.left.le, idealInclusion_res D Z T.hom.le]
    apply Subtype.ext
    funext r hr
    have heq := he r.property.2
    simp only [pow_one] at heq
    have hfv := functionOfSection_at D W.left (idealInclusion D Z W.left t) ⟨r.val, r.property.1⟩
    have hgv := functionOfSection_at D U (idealInclusion D Z U s) ⟨r.val, W.hom.le r.property.1⟩
    change f r.val = g r.val * a r.val at heq
    change (idealInclusion D Z W.left t).val ⟨r.val, r.property.1⟩ hr =
      a r.val * (idealInclusion D Z U s).val ⟨r.val, W.hom.le r.property.1⟩ hr
    exact hfv.symm.trans (heq.trans ((mul_comm _ _).trans (congrArg (a r.val * ·) hgv)))
  rw [hlin]
  exact Submodule.smul_mem _ aS hs

def idealGeneratingSections
    (s : IdealSection (E := ℂ × ℂ) D Z U)
    (hgen : ∀ q : U, Ideal.span {sectionGerm D U q (idealInclusion D Z U s)} =
      centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) (ambientSubset D Z) (q.val : X)) :
    ((idealSheaf (E := ℂ × ℂ) D Z).over U).GeneratingSections :=
  generatingSections_over_of_locally_span (idealSheaf D Z) U (fun _ : PUnit => s)
    (ideal_generator_locally_span D Z U s hgen)

instance idealGeneratingSections_finite
    (s : IdealSection (E := ℂ × ℂ) D Z U)
    (hgen : ∀ q : U, Ideal.span {sectionGerm D U q (idealInclusion D Z U s)} =
      centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) (ambientSubset D Z) (q.val : X)) :
    (idealGeneratingSections D Z U s hgen).IsFiniteType where
  finite := inferInstanceAs (Finite PUnit)

end
end Ueda.AnalyticSheaf
