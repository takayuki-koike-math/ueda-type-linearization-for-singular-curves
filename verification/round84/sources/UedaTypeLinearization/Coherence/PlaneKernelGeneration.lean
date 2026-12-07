module
public import UedaTypeLinearization.Coherence.PlaneRelationSections

/-! Oka I's uniform analytic relations generate the actual kernel sheaf locally. -/
@[expose] public section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff
namespace Ueda.SiteSections
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open AnalyticSheaf Oka
variable (D : Opens (ℂ × ℂ)) (U : Opens D) {I : Type} [Fintype I] [DecidableEq I]
variable (φ : SheafOfModules.free (R := (structureSheaf (E := ℂ × ℂ) D).over U) I ⟶ SheafOfModules.unit ((structureSheaf (E := ℂ × ℂ) D).over U))
variable {p : ℂ × ℂ} (A : PlaneRelationGenerators (freeImageFunction D U φ) p)

theorem relationKernelSection_locally_span
    (W : Over (relationObject D U φ A)) (t : (kernel φ).val.obj (op W.left))
    (q : D) (hq : q ∈ W.left.left) :
    ∃ (T : Over (relationObject D U φ A)) (j : T ⟶ W), q ∈ T.left.left ∧
      res (kernel φ) j.left t ∈ Submodule.span (((structureSheaf (E := ℂ × ℂ) D).over U).obj.obj (op T.left))
        (Set.range (fun l => res (kernel φ) T.hom (relationKernelSection D U φ A l))) := by
  let x := kernelInclusion φ W.left t
  let g (i : I) := functionOfSection D W.left.left (freeCoordinate ((structureSheaf (E := ℂ × ℂ) D).over U) W.left i x)
  have hg (i : I) : AnalyticAt ℂ (g i) q.val :=
    functionOfSection_analytic D W.left.left _ q.val ⟨q, hq, rfl⟩
  have hqA : q.val ∈ A.domain := (W.hom.left.le hq).2
  have hrel : ∀ᶠ z in 𝓝 q.val, ∑ i, freeImageFunction D U φ i z * g i z = 0 := by
    filter_upwards [(ambientOpen D W.left.left).isOpen.mem_nhds ⟨q, hq, rfl⟩] with z hz
    obtain ⟨r, hr, rfl⟩ := hz
    have he := freeImageFunction_relation D U φ W.left x
      (kernelInclusion_condition φ W.left t) ⟨r, hr⟩
    have hgv (i : I) : g i r.val =
        sectionValue ⟨r, hr⟩ (freeCoordinate ((structureSheaf (E := ℂ × ℂ) D).over U) W.left i x) :=
      functionOfSection_value D W.left.left _ ⟨r, hr⟩
    simpa only [hgv] using he
  obtain ⟨c, hc, he⟩ := A.local_combination q.val hqA g hg hrel
  have hca : ∀ᶠ z in 𝓝 q.val, ∀ l, AnalyticAt ℂ (c l) z :=
    Filter.eventually_all.mpr (fun l => (hc l).eventually_analyticAt)
  obtain ⟨B, hBsub, hB, hqB⟩ := mem_nhds_iff.mp (hca.and he)
  let Topen : Opens D := W.left.left ⊓ ⟨Subtype.val ⁻¹' B, hB.preimage continuous_subtype_val⟩
  let Tbase : Over U := Over.mk (homOfLE (show Topen ≤ U from inf_le_left.trans W.left.hom.le))
  let T : Over (relationObject D U φ A) :=
    Over.mk (Over.homMk (homOfLE (show Topen ≤ (relationObject D U φ A).left from
      inf_le_left.trans W.hom.left.le)) : Tbase ⟶ relationObject D U φ A)
  let j : T ⟶ W := Over.homMk (Over.homMk (homOfLE inf_le_left))
  let cs (l : Fin A.count) : Section (E := ℂ × ℂ) D univ Topen :=
    sectionOfAnalytic D Topen (c l) (by
      rintro z ⟨r, hr, rfl⟩
      exact (hBsub hr.2).1 l)
  refine ⟨T, j, ⟨hq, hqB⟩, ?_⟩
  apply (Submodule.mem_span_range_iff_exists_fun _).mpr
  refine ⟨cs, ?_⟩
  apply kernelInclusion_injective φ T.left
  rw [map_sum]
  apply free_section_ext ((structureSheaf (E := ℂ × ℂ) D).over U) T.left
  intro i
  change (freeProjection ((structureSheaf (E := ℂ × ℂ) D).over U) i).val.app (op T.left) _ = _
  rw [map_sum]
  apply section_ext_value (U := Topen)
  intro r
  rw [map_sum]
  have hterm (l : Fin A.count) :
      sectionValue r ((freeProjection ((structureSheaf (E := ℂ × ℂ) D).over U) i).val.app (op T.left)
        (kernelInclusion φ T.left
          (cs l • res (kernel φ) T.hom (relationKernelSection D U φ A l)))) =
        c l r.val * A.generator l i r.val := by
    rw [map_smul, map_smul, kernelInclusion_res, relationKernelSection_inclusion]
    change sectionValue r (cs l *
      (show Section (E := ℂ × ℂ) D univ Topen from
        freeCoordinate ((structureSheaf (E := ℂ × ℂ) D).over U) T.left i
          (res (SheafOfModules.free (R := (structureSheaf (E := ℂ × ℂ) D).over U) I)
            T.hom (relationVector D U φ A l)))) = _
    rw [map_mul, freeCoordinate_res]
    change c l r.val * sectionValue r (((structureSheaf (E := ℂ × ℂ) D).over U).obj.map T.hom.op
      (freeCoordinate ((structureSheaf (E := ℂ × ℂ) D).over U) (relationObject D U φ A) i
        (freeVector ((structureSheaf (E := ℂ × ℂ) D).over U) _ _))) = _
    rw [freeCoordinate_vector]
    rfl
  simp only [hterm]
  rw [kernelInclusion_res]
  change _ = sectionValue r (freeCoordinate ((structureSheaf (E := ℂ × ℂ) D).over U) T.left i
    (res (SheafOfModules.free (R := (structureSheaf (E := ℂ × ℂ) D).over U) I) j.left x))
  rw [freeCoordinate_res]
  have hv : sectionValue r (((structureSheaf (E := ℂ × ℂ) D).over U).obj.map j.left.op
      (freeCoordinate ((structureSheaf (E := ℂ × ℂ) D).over U) W.left i x)) = g i r.val := by
    exact (functionOfSection_value D W.left.left _ ⟨r.val, r.property.1⟩).symm
  rw [hv]
  exact ((hBsub r.property.2).2 i).symm

def planeRelationGeneratingSections :
    ((kernel φ).over (relationObject D U φ A)).GeneratingSections :=
  overGeneratingSections_of_locally_span (kernel φ) (relationObject D U φ A)
    (relationKernelSection D U φ A) (relationKernelSection_locally_span D U φ A)

instance planeRelationGeneratingSections_finite :
    (planeRelationGeneratingSections D U φ A).IsFiniteType where
  finite := inferInstanceAs (Finite (Fin A.count))

theorem plane_kernel_isFiniteType : (kernel φ).IsFiniteType := by
  apply isFiniteType_over_of_generators
  intro q hq
  obtain ⟨A⟩ := exists_planeRelationGenerators (freeImageFunction D U φ) q.val
    (fun i => freeImageFunction_analytic D U φ i q.val ⟨q, hq, rfl⟩)
  exact ⟨relationObject D U φ A, ⟨hq, A.point_mem⟩,
    planeRelationGeneratingSections D U φ A, inferInstance⟩

end
end Ueda.SiteSections
