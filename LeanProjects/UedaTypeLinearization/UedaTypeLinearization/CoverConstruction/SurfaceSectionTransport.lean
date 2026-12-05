module

public import UedaTypeLinearization.LocalExtension.CoordinateExtensionTransport
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Bounded holomorphic sections on a charted surface and chart transport

Round12: NEW, NOT COMPILED at delivery.
The model is C². The functions on a subset are actual bounded continuous
functions with local ambient representatives, using the UNCHANGED core's
LocallyHolomorphicOnSubset. This does not identify a nonreduced structure
sheaf with a set. A chart pullback has norm at most 1, irrespective of the
norm of its derivative. No new classical background proposition is used.
-/

@[expose] public section

open Set
open scoped Topology ContDiff Manifold BoundedContinuousFunction

namespace Ueda.Extension

noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [TopologicalSpace Y] [ChartedSpace (ℂ × ℂ) Y]

/-- A total representative used only for the core's local restriction predicate. -/
def surfaceSectionAmbient (S : Set X) (f : ↥S → ℂ) : X → ℂ := by
  classical
  exact fun x => if hx : x ∈ S then f ⟨x, hx⟩ else 0

@[simp] theorem surfaceSectionAmbient_apply_mem (S : Set X) (f : ↥S → ℂ)
    (x : X) (hx : x ∈ S) : surfaceSectionAmbient S f x = f ⟨x, hx⟩ := by
  simp only [surfaceSectionAmbient, dif_pos hx]

/-- Actual sections on S, with the supremum norm, not an unspecified norm. -/
def surfaceBoundedHolomorphicSections (S : Set X) : Submodule ℂ (↥S →ᵇ ℂ) where
  carrier := {f | LocallyHolomorphicOnSubset 𝓘(ℂ, ℂ × ℂ) S (surfaceSectionAmbient S f)}
  zero_mem' := by
    intro x hx
    refine ⟨univ, isOpen_univ, mem_univ x, fun _ => 0, contMDiffOn_const, ?_⟩
    intro y hy
    simp [surfaceSectionAmbient, hy.1]
  add_mem' := by
    intro f g hf hg x hx
    obtain ⟨U, hU, hxU, F, hF, hFf⟩ := hf x hx
    obtain ⟨V, hV, hxV, G, hG, hGg⟩ := hg x hx
    refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, fun z => F z + G z,
      (hF.mono inter_subset_left).add (hG.mono inter_subset_right), ?_⟩
    intro y hy
    have h1 := hFf (show y ∈ S ∩ U from ⟨hy.1, hy.2.1⟩)
    have h2 := hGg (show y ∈ S ∩ V from ⟨hy.1, hy.2.2⟩)
    rw [surfaceSectionAmbient_apply_mem S (f + g : ↥S →ᵇ ℂ) y hy.1]
    change F y + G y = f ⟨y, hy.1⟩ + g ⟨y, hy.1⟩
    rw [surfaceSectionAmbient_apply_mem S f y hy.1] at h1
    rw [surfaceSectionAmbient_apply_mem S g y hy.1] at h2
    exact congrArg₂ (fun a b : ℂ => a + b) h1 h2
  smul_mem' := by
    intro k f hf x hx
    obtain ⟨U, hU, hxU, F, hF, hFf⟩ := hf x hx
    refine ⟨U, hU, hxU, fun z => k * F z, contMDiffOn_const.mul hF, ?_⟩
    intro y hy
    rw [surfaceSectionAmbient_apply_mem S (k • f : ↥S →ᵇ ℂ) y hy.1]
    change k * F y = k * f ⟨y, hy.1⟩
    have he := hFf hy
    rw [surfaceSectionAmbient_apply_mem S f y hy.1] at he
    exact congrArg (fun a : ℂ => k * a) he

/-- In the plane this is the previously verified function space, not a newly
assumed comparison of structure sheaves. Proofs in the Submodule record are
irrelevant; its carrier is definitionally the same local condition. -/
theorem surfaceBoundedHolomorphicSections_plane (S : Set (ℂ × ℂ)) :
    surfaceBoundedHolomorphicSections S = boundedHolomorphicSections S := by
  ext f
  rfl

/-- Local representatives compose with a holomorphic map defined on an open
neighborhood of S. The map need not be holomorphic outside that neighborhood. -/
def surfaceSectionPullback (A : X → Y) (O : Set X) (hO : IsOpen O)
    (hA : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ A O)
    (S : Set X) (T : Set Y) (hSO : S ⊆ O) (hST : MapsTo A S T)
    (f : ↥(surfaceBoundedHolomorphicSections T)) :
    ↥(surfaceBoundedHolomorphicSections S) := by
  have hAc : Continuous (fun z : ↥S => A z.val) :=
    (hA.continuousOn.mono hSO).domRestrict
  let g : ↥S →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => f.val ⟨A z.val, hST z.property⟩)
    (f.val.continuous.comp (hAc.subtype_mk (fun z => hST z.property)))
    ‖f‖ (fun z => BoundedContinuousFunction.norm_coe_le_norm f.val _)
  refine ⟨g, ?_⟩
  intro x hx
  obtain ⟨W, hW, hxW, F, hF, hFf⟩ := f.property (A x) (hST hx)
  refine ⟨O ∩ A ⁻¹' W, hA.continuousOn.isOpen_inter_preimage hO hW,
    ⟨hSO hx, hxW⟩, fun z => F (A z),
    hF.comp (hA.mono inter_subset_left) (fun z hz => hz.2), ?_⟩
  intro y hy
  rw [surfaceSectionAmbient_apply_mem S g y hy.1]
  change F (A y) = f.val ⟨A y, hST hy.1⟩
  have he := hFf (show A y ∈ T ∩ W from ⟨hST hy.1, hy.2.2⟩)
  rw [surfaceSectionAmbient_apply_mem T f.val (A y) (hST hy.1)] at he
  exact he

@[simp] theorem surfaceSectionPullback_apply (A : X → Y) (O : Set X) (hO : IsOpen O)
    (hA : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ A O)
    (S : Set X) (T : Set Y) (hSO : S ⊆ O) (hST : MapsTo A S T)
    (f : ↥(surfaceBoundedHolomorphicSections T)) (z : ↥S) :
    (surfaceSectionPullback A O hO hA S T hSO hST f).val z =
      f.val ⟨A z.val, hST z.property⟩ := rfl

theorem norm_surfaceSectionPullback_le (A : X → Y) (O : Set X) (hO : IsOpen O)
    (hA : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ A O)
    (S : Set X) (T : Set Y) (hSO : S ⊆ O) (hST : MapsTo A S T)
    (f : ↥(surfaceBoundedHolomorphicSections T)) :
    ‖surfaceSectionPullback A O hO hA S T hSO hST f‖ ≤ ‖f‖ := by
  change ‖(surfaceSectionPullback A O hO hA S T hSO hST f).val‖ ≤ ‖f.val‖
  apply (BoundedContinuousFunction.norm_le (norm_nonneg f.val)).mpr
  intro z
  rw [surfaceSectionPullback_apply]
  exact BoundedContinuousFunction.norm_coe_le_norm f.val _

/-- A contraction between the actual normed spaces of local holomorphic sections. -/
def surfaceSectionsPullback (A : X → Y) (O : Set X) (hO : IsOpen O)
    (hA : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ A O)
    (S : Set X) (T : Set Y) (hSO : S ⊆ O) (hST : MapsTo A S T) :
    ↥(surfaceBoundedHolomorphicSections T) →L[ℂ]
      ↥(surfaceBoundedHolomorphicSections S) := by
  let L : ↥(surfaceBoundedHolomorphicSections T) →ₗ[ℂ]
      ↥(surfaceBoundedHolomorphicSections S) := {
    toFun := surfaceSectionPullback A O hO hA S T hSO hST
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
    change ‖surfaceSectionPullback A O hO hA S T hSO hST f‖ ≤ (1 : ℝ) * ‖f‖
    simpa only [one_mul] using norm_surfaceSectionPullback_le A O hO hA S T hSO hST f)

@[simp] theorem surfaceSectionsPullback_apply (A : X → Y) (O : Set X) (hO : IsOpen O)
    (hA : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ A O)
    (S : Set X) (T : Set Y) (hSO : S ⊆ O) (hST : MapsTo A S T)
    (f : ↥(surfaceBoundedHolomorphicSections T)) (z : ↥S) :
    (surfaceSectionsPullback A O hO hA S T hSO hST f).val z =
      f.val ⟨A z.val, hST z.property⟩ := rfl

theorem norm_surfaceSectionsPullback_apply_le (A : X → Y) (O : Set X) (hO : IsOpen O)
    (hA : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ A O)
    (S : Set X) (T : Set Y) (hSO : S ⊆ O) (hST : MapsTo A S T)
    (f : ↥(surfaceBoundedHolomorphicSections T)) :
    ‖surfaceSectionsPullback A O hO hA S T hSO hST f‖ ≤ ‖f‖ :=
  norm_surfaceSectionPullback_le A O hO hA S T hSO hST f

/-- Transport an existing right inverse through an ACTUAL holomorphic chart.
The hypotheses specify domains and chart maps only; existence of the target
operator is proved, not assumed. The same D is preserved. -/
theorem exists_boundedLinear_extension_of_surface_chart
    (e : OpenPartialHomeomorph X Y)
    (he : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ e e.source)
    (hei : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ e.symm e.target)
    (S V : Set Y) (S' V' : Set X) (hSV : S ⊆ V) (hS'V' : S' ⊆ V')
    (hVt : V ⊆ e.target) (hV's : V' ⊆ e.source)
    (hSf : MapsTo e S' S) (hSb : MapsTo e.symm S S') (hVf : MapsTo e V' V)
    (D : ℝ) (hD : 0 ≤ D)
    (E : ↥(surfaceBoundedHolomorphicSections S) →L[ℂ]
      ↥(surfaceBoundedHolomorphicSections V))
    (hE : ‖E‖ ≤ D)
    (hres : ∀ f, ∀ z : ↥S, (E f).val ⟨z.val, hSV z.property⟩ = f.val z) :
    ∃ E' : ↥(surfaceBoundedHolomorphicSections S') →L[ℂ]
        ↥(surfaceBoundedHolomorphicSections V'),
      ‖E'‖ ≤ D ∧ ∀ f, ∀ z : ↥S',
        (E' f).val ⟨z.val, hS'V' z.property⟩ = f.val z := by
  let Tin := surfaceSectionsPullback e.symm e.target e.open_target hei S S'
    (hSV.trans hVt) hSb
  let Tout := surfaceSectionsPullback e e.source e.open_source he V' V hV's hVf
  let E' := Tout.comp (E.comp Tin)
  refine ⟨E', ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ hD
    intro f
    calc
      ‖E' f‖ ≤ ‖E (Tin f)‖ := norm_surfaceSectionsPullback_apply_le
        e e.source e.open_source he V' V hV's hVf (E (Tin f))
      _ ≤ D * ‖Tin f‖ :=
        (E.le_opNorm _).trans (mul_le_mul_of_nonneg_right hE (norm_nonneg _))
      _ ≤ D * ‖f‖ := mul_le_mul_of_nonneg_left
        (norm_surfaceSectionsPullback_apply_le e.symm e.target e.open_target hei
          S S' (hSV.trans hVt) hSb f) hD
  · intro f z
    change (E (Tin f)).val ⟨e z.val, hVf (hS'V' z.property)⟩ = f.val z
    have hpoint := hres (Tin f) ⟨e z.val, hSf z.property⟩
    calc
      (E (Tin f)).val ⟨e z.val, hVf (hS'V' z.property)⟩ =
          (Tin f).val ⟨e z.val, hSf z.property⟩ := hpoint
      _ = f.val ⟨e.symm (e z.val), hSb (hSf z.property)⟩ := rfl
      _ = f.val z := congrArg f.val (Subtype.ext (e.left_inv (hV's (hS'V' z.property))))

end
end Ueda.Extension
