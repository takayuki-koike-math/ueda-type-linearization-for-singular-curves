module

public import UedaTypeLinearization.LocalExtension.BoundedRemainderOperator
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Transport the actual bounded extension through complex-linear coordinates

Round11: NEW, UNCOMPILED at delivery. No new background is used.

Scalar sup norms are not multiplied by the norm of the coordinate map.
Pullback is a contraction, and inverse pullback transports a right inverse
with the SAME D. The domains and the local ambient holomorphic functions
are actual subsets/functions, not an unspecified bundle isomorphism.
-/

@[expose] public section

open Set
open scoped Topology ContDiff Manifold BoundedContinuousFunction

namespace Ueda.Extension

noncomputable section

/-- Pullback of a bounded holomorphic function along a continuous complex-linear
map, on explicitly related subsets. The holomorphic witness is constructed by
composition on the preimage of its open neighborhood. -/
def boundedSectionLinearPullback
    (A : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (S T : Set (ℂ × ℂ)) (hST : MapsTo A S T)
    (f : ↥(boundedHolomorphicSections T)) : ↥(boundedHolomorphicSections S) := by
  let g : ↥S →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => f.val ⟨A z.val, hST z.property⟩)
    (f.val.continuous.comp
      ((A.continuous.comp continuous_subtype_val).subtype_mk (fun z => hST z.property)))
    ‖f‖ (fun z => BoundedContinuousFunction.norm_coe_le_norm f.val _)
  refine ⟨g, ?_⟩
  intro z hz
  obtain ⟨W, hW, hzW, F, hF, hFf⟩ := f.property (A z) (hST hz)
  refine ⟨A ⁻¹' W, hW.preimage A.continuous, hzW,
    fun w => F (A w), hF.comp A.contMDiffOn (fun _ hw => hw), ?_⟩
  intro w hw
  rw [sectionAmbient_apply_mem S g w hw.1]
  change F (A w) = f.val ⟨A w, hST hw.1⟩
  have he := hFf (show A w ∈ T ∩ W from ⟨hST hw.1, hw.2⟩)
  rw [sectionAmbient_apply_mem T f.val (A w) (hST hw.1)] at he
  exact he

@[simp] theorem boundedSectionLinearPullback_apply
    (A : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (S T : Set (ℂ × ℂ)) (hST : MapsTo A S T)
    (f : ↥(boundedHolomorphicSections T)) (z : ↥S) :
    (boundedSectionLinearPullback A S T hST f).val z =
      f.val ⟨A z.val, hST z.property⟩ := rfl

theorem norm_boundedSectionLinearPullback_le
    (A : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (S T : Set (ℂ × ℂ)) (hST : MapsTo A S T)
    (f : ↥(boundedHolomorphicSections T)) :
    ‖boundedSectionLinearPullback A S T hST f‖ ≤ ‖f‖ := by
  change ‖(boundedSectionLinearPullback A S T hST f).val‖ ≤ ‖f.val‖
  apply (BoundedContinuousFunction.norm_le (norm_nonneg f.val)).mpr
  intro z
  rw [boundedSectionLinearPullback_apply]
  exact BoundedContinuousFunction.norm_coe_le_norm f.val _

/-- Pullback bundled as a continuous linear map, with operator norm at most 1. -/
def boundedSectionsLinearPullback
    (A : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (S T : Set (ℂ × ℂ)) (hST : MapsTo A S T) :
    ↥(boundedHolomorphicSections T) →L[ℂ] ↥(boundedHolomorphicSections S) := by
  let L : ↥(boundedHolomorphicSections T) →ₗ[ℂ] ↥(boundedHolomorphicSections S) := {
    toFun := boundedSectionLinearPullback A S T hST
    map_add' := by
      intro f g
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro z
      rfl
    map_smul' := by
      intro k f
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro z
      rfl
  }
  exact L.mkContinuous 1 (fun f => by
    change ‖boundedSectionLinearPullback A S T hST f‖ ≤ (1 : ℝ) * ‖f‖
    simpa only [one_mul] using norm_boundedSectionLinearPullback_le A S T hST f)

@[simp] theorem boundedSectionsLinearPullback_apply
    (A : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (S T : Set (ℂ × ℂ)) (hST : MapsTo A S T)
    (f : ↥(boundedHolomorphicSections T)) (z : ↥S) :
    (boundedSectionsLinearPullback A S T hST f).val z =
      f.val ⟨A z.val, hST z.property⟩ := rfl

theorem norm_boundedSectionsLinearPullback_apply_le
    (A : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (S T : Set (ℂ × ℂ)) (hST : MapsTo A S T)
    (f : ↥(boundedHolomorphicSections T)) :
    ‖boundedSectionsLinearPullback A S T hST f‖ ≤ ‖f‖ :=
  norm_boundedSectionLinearPullback_le A S T hST f

theorem norm_boundedSectionsLinearPullback_le_one
    (A : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (S T : Set (ℂ × ℂ)) (hST : MapsTo A S T) :
    ‖boundedSectionsLinearPullback A S T hST‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  simpa only [one_mul] using norm_boundedSectionsLinearPullback_apply_le A S T hST f

/-- Transport an actual extension operator through a linear coordinate
isomorphism, with the same norm bound and an actual pointwise right-inverse
identity. Giving the two centers explicitly avoids a dependent-type cast of
subtype membership proofs. No extension is assumed on the target side. -/
theorem exists_boundedLinear_extension_of_linear_coordinates
    (L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ))
    (S V S' V' : Set (ℂ × ℂ)) (hSV : S ⊆ V) (hS'V' : S' ⊆ V')
    (hSf : MapsTo L S S') (hSb : MapsTo L.symm S' S) (hVb : MapsTo L.symm V' V)
    (D : ℝ) (hD : 0 ≤ D)
    (E : ↥(boundedHolomorphicSections S) →L[ℂ] ↥(boundedHolomorphicSections V))
    (hE : ‖E‖ ≤ D)
    (hres : ∀ f, ∀ z : ↥S, (E f).val ⟨z.val, hSV z.property⟩ = f.val z) :
    ∃ E' : ↥(boundedHolomorphicSections S') →L[ℂ] ↥(boundedHolomorphicSections V'),
      ‖E'‖ ≤ D ∧
      ∀ f, ∀ z : ↥S', (E' f).val ⟨z.val, hS'V' z.property⟩ = f.val z := by
  let Tin := boundedSectionsLinearPullback L.toContinuousLinearMap S S' hSf
  let Tout := boundedSectionsLinearPullback L.symm.toContinuousLinearMap V' V hVb
  let E' := Tout.comp (E.comp Tin)
  refine ⟨E', ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ hD
    intro f
    calc
      ‖E' f‖ ≤ ‖E (Tin f)‖ :=
        norm_boundedSectionsLinearPullback_apply_le
          L.symm.toContinuousLinearMap V' V hVb (E (Tin f))
      _ ≤ D * ‖Tin f‖ :=
        (E.le_opNorm _).trans (mul_le_mul_of_nonneg_right hE (norm_nonneg _))
      _ ≤ D * ‖f‖ := mul_le_mul_of_nonneg_left
        (norm_boundedSectionsLinearPullback_apply_le
          L.toContinuousLinearMap S S' hSf f) hD
  · intro f z
    change (E (Tin f)).val ⟨L.symm z.val, hVb (hS'V' z.property)⟩ = f.val z
    have hpoint := hres (Tin f) ⟨L.symm z.val, hSb z.property⟩
    calc
      (E (Tin f)).val ⟨L.symm z.val, hVb (hS'V' z.property)⟩ =
          (Tin f).val ⟨L.symm z.val, hSb z.property⟩ := hpoint
      _ = f.val ⟨L (L.symm z.val), hSf (hSb z.property)⟩ := rfl
      _ = f.val z := congrArg f.val (Subtype.ext (L.apply_symm_apply z.val))

/-- Image of the actual zero set of the pulled-back equation. -/
theorem image_equation_zeroSet_linear
    (L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ)) (s : ℂ × ℂ → ℂ) (V : Set (ℂ × ℂ)) :
    L '' {z | z ∈ V ∧ s (L z) = 0} = {w | w ∈ L '' V ∧ s w = 0} := by
  ext w
  constructor
  · rintro ⟨z, ⟨hz, hs⟩, rfl⟩
    exact ⟨mem_image_of_mem L hz, hs⟩
  · rintro ⟨⟨z, hz, rfl⟩, hs⟩
    exact ⟨z, ⟨hz, hs⟩, rfl⟩

end
end Ueda.Extension
