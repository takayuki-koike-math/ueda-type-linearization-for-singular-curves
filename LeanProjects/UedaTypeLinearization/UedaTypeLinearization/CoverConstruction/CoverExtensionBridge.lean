module

public import UedaTypeLinearization.CoverConstruction.MixedAmbientCover
public import UedaTypeLinearization.LocalExtension.RankOneExtensionBridge

/-!
# Feed the constructed mixed operators to the inherited extension interface

Round13: NEW, UNCOMPILED. Bounded, locally ambient-holomorphic functions are
converted to the actual section space, not assumed continuous separately.
The operator is then evaluated on this section; the same D works for every
input and every nonnegative bound. In rank one the verified core reuses D
in every degree. No coefficient sheaf, Taylor system, or whole PreparedCover
is produced merely by this adapter.
-/
@[expose] public section
open Set Filter
open scoped Topology ContDiff Manifold BoundedContinuousFunction
namespace Ueda.Extension
noncomputable section

section Sections
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]

/-- Local representatives give within-set smoothness, hence continuity of
actual section values. This does not treat S as a manifold or as nonreduced. -/
theorem surfaceLocalHolomorphic_contMDiffOn {S : Set X} {a : X → ℂ}
    (ha : Ueda.LocallyHolomorphicOnSubset 𝓘(ℂ, ℂ × ℂ) S a) :
    ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ a S := by
  intro x hx
  obtain ⟨W, hW, hxW, f, hf, hfa⟩ := ha x hx
  apply (hf.contMDiffAt (hW.mem_nhds hxW)).contMDiffWithinAt.congr_of_eventuallyEq_of_mem _ hx
  have hnear : W ∈ 𝓝[S] x := nhdsWithin_le_nhds (hW.mem_nhds hxW)
  filter_upwards [hnear, self_mem_nhdsWithin] with y hyW hyS
  exact (hfa ⟨hyS, hyW⟩).symm

/-- A concrete bounded section associated to a bounded total representative. -/
def surfaceBoundedSectionOfTotal (S : Set X) (a : X → ℂ)
    (ha : Ueda.LocallyHolomorphicOnSubset 𝓘(ℂ, ℂ × ℂ) S a)
    (M : ℝ) (hbound : ∀ x ∈ S, ‖a x‖ ≤ M) :
    ↥(surfaceBoundedHolomorphicSections S) := by
  let f : ↥S →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => a x.val) (surfaceLocalHolomorphic_contMDiffOn ha).continuousOn.domRestrict
    M (fun x => hbound x.val x.property)
  refine ⟨f, ?_⟩
  intro x hx
  obtain ⟨W, hW, hxW, g, hg, hga⟩ := ha x hx
  refine ⟨W, hW, hxW, g, hg, ?_⟩
  intro y hy
  rw [surfaceSectionAmbient_apply_mem S f y hy.1]
  exact hga hy

@[simp] theorem surfaceBoundedSectionOfTotal_apply (S : Set X) (a : X → ℂ)
    (ha : Ueda.LocallyHolomorphicOnSubset 𝓘(ℂ, ℂ × ℂ) S a)
    (M : ℝ) (hbound : ∀ x ∈ S, ‖a x‖ ≤ M) (x : ↥S) :
    (surfaceBoundedSectionOfTotal S a ha M hbound).val x = a x.val := rfl

theorem norm_surfaceBoundedSectionOfTotal_le (S : Set X) (a : X → ℂ)
    (ha : Ueda.LocallyHolomorphicOnSubset 𝓘(ℂ, ℂ × ℂ) S a)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x ∈ S, ‖a x‖ ≤ M) :
    ‖surfaceBoundedSectionOfTotal S a ha M hbound‖ ≤ M := by
  change ‖(surfaceBoundedSectionOfTotal S a ha M hbound).val‖ ≤ M
  exact (BoundedContinuousFunction.norm_le hM).mpr (fun x => hbound _ x.property)

/-- A checked operator and restriction equation imply exactly the old scalar
extension interface, with the SAME set and constant. -/
def scalarExtensionOfSurfaceOperator
    (S V : Set X) (hSV : S ⊆ V) (hV : IsOpen V) (D : ℝ) (hD : 0 ≤ D)
    (E : ↥(surfaceBoundedHolomorphicSections S) →L[ℂ] ↥(surfaceBoundedHolomorphicSections V))
    (hE : ‖E‖ ≤ D)
    (hres : ∀ f, ∀ x : ↥S, (E f).val ⟨x.val, hSV x.property⟩ = f.val x) :
    Ueda.ScalarBoundedHolomorphicExtension 𝓘(ℂ, ℂ × ℂ) S V D where
  ambient_open := hV
  center_subset := hSV
  factor_nonneg := hD
  extend := by
    intro a ha M hM hbound
    let f := surfaceBoundedSectionOfTotal S a ha M hbound
    let g := E f
    refine ⟨surfaceSectionAmbient V g.val, surfaceLocalHolomorphic_contMDiffOn g.property, ?_, ?_⟩
    · intro x hx
      rw [surfaceSectionAmbient_apply_mem V g.val x (hSV hx)]
      exact hres f ⟨x,hx⟩
    · intro x hx
      rw [surfaceSectionAmbient_apply_mem V g.val x hx]
      calc
        ‖g.val ⟨x,hx⟩‖ ≤ ‖g‖ := BoundedContinuousFunction.norm_coe_le_norm g.val _
        _ ≤ D * ‖f‖ := (E.le_opNorm f).trans
          (mul_le_mul_of_nonneg_right hE (norm_nonneg f))
        _ ≤ D * M := mul_le_mul_of_nonneg_left
          (norm_surfaceBoundedSectionOfTotal_le S a ha M hM hbound) hD

end Sections

section Cover
variable {X J K : Type*} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J] [Fintype K]
  {p : J → X} {s : J → X → ℂ} {O : J → Set X} {C : Set X}
  {F : FiniteSingularPatchFamily p s O} {R : K → RegularProductChart C}

/-- The actual mixed operators supply scalar extension on C ∩ V_i. -/
theorem MixedAmbientCover.scalarExtension (M : MixedAmbientCover F R) (i : J ⊕ K) :
    Ueda.ScalarBoundedHolomorphicExtension 𝓘(ℂ, ℂ × ℂ)
      (C ∩ M.domain i) (M.domain i) F.bound := by
  have h := scalarExtensionOfSurfaceOperator (M.center i) (M.domain i)
    (M.shrinking.actualCenter_subset M.width M.width_pos M.width_lt i)
    (M.domain_open i) F.bound (zero_le_one.trans F.one_le_bound)
    (M.extension i) (M.norm_extension_le i) (M.extension_restricts i)
  rw [M.center_eq_inter i] at h
  exact h

/-- Regular and singular labels are actual summands of the finite index set. -/
def MixedAmbientCover.regular (_M : MixedAmbientCover F R) : J ⊕ K → Prop :=
  Sum.elim (fun _ => False) (fun _ => True)

def MixedAmbientCover.retraction (M : MixedAmbientCover F R) (i : J ⊕ K)
    (hi : M.regular i) :
    Ueda.HolomorphicRetraction 𝓘(ℂ, ℂ × ℂ) (C ∩ M.domain i) (M.domain i) := by
  cases i with
  | inl j => exact False.elim hi
  | inr k => exact (M.shrinking.regularPatch M.width M.width_pos M.width_lt k).retraction

end Cover

/-- The inherited rank-one coefficient extension now receives the constructed
mixed domains and operators. q is quantified AFTER the common F.bound. The
inherited core has universe-zero index/ambient types, retained here. -/
theorem MixedAmbientCover.degreeExtension
    {X J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J] [Fintype K]
    {p : J → X} {s : J → X → ℂ} {O : J → Set X} {C : Set X}
    {F : FiniteSingularPatchFamily p s O} {R : K → RegularProductChart C}
    (M : MixedAmbientCover F R) (q : ℕ) :
    Ueda.DegreePolynomialExtension (ι := Fin 1) 𝓘(ℂ, ℂ × ℂ) C M.domain
      M.regular M.retraction q F.bound := by
  classical
  exact rankOne_degreePolynomialExtension_of_scalar 𝓘(ℂ, ℂ × ℂ) C M.domain
    M.regular M.retraction F.bound F.one_le_bound (fun i _ => M.scalarExtension i) q

end
end Ueda.Extension
