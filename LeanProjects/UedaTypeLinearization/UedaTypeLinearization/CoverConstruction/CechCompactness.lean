module

public import UedaTypeLinearization.Background.ReducedCurveMontel
public import Mathlib.Topology.Separation.Regular

/-! Compact cores, boundedness of every primitive of a bounded coboundary,
and the elementary linear operations used by the normal-family proof. -/

@[expose] public section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff BigOperators
namespace Ueda
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X J : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem locallyHolomorphic_continuousOn {S : Set X} {a : X → ℂ}
    (ha : LocallyHolomorphicOnSubset 𝓘(ℂ, ℂ × ℂ) S a) : ContinuousOn a S := by
  intro x hx
  obtain ⟨W, hW, hxW, f, hf, he⟩ := ha x hx
  have hc : ContinuousAt f x := (hf.continuousOn x hxW).continuousAt (hW.mem_nhds hxW)
  have hevent : f =ᶠ[𝓝[S] x] a := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hW.mem_nhds hxW)] with y hy hyW
    exact he ⟨hy, hyW⟩
  change Tendsto a (𝓝[S] x) (𝓝 (a x))
  rw [← he ⟨hx, hxW⟩]
  exact hc.continuousWithinAt.congr' hevent

theorem locallyHolomorphic_sub {S : Set X} {a b : X → ℂ}
    (ha : LocallyHolomorphicOnSubset 𝓘(ℂ, ℂ × ℂ) S a)
    (hb : LocallyHolomorphicOnSubset 𝓘(ℂ, ℂ × ℂ) S b) :
    LocallyHolomorphicOnSubset 𝓘(ℂ, ℂ × ℂ) S (fun x => a x - b x) := by
  intro x hx
  obtain ⟨U, hU, hxU, f, hf, he⟩ := ha x hx
  obtain ⟨V, hV, hxV, g, hg, he'⟩ := hb x hx
  refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, fun y => f y - g y,
    (hf.mono inter_subset_left).sub (hg.mono inter_subset_right), ?_⟩
  intro y hy
  change f y - g y = a y - b y
  rw [he ⟨hy.1, hy.2.1⟩, he' ⟨hy.1, hy.2.2⟩]

def ScalarCechBound (C : Set X) (V : J → Set X) (a : J → X → ℂ) (M : ℝ) : Prop :=
  ∀ j x, x ∈ C ∩ V j → ‖a j x‖ ≤ M

def scalarCoboundary (τ : J → J → X → ℂ) (a : J → X → ℂ) : J → J → X → ℂ :=
  fun j k x => τ j k x * a k x - a j x

structure CompactCoverCore (C : Set X) (V : J → Set X) where
  Index : Type
  [finite : Fintype Index]
  source : Index → J
  domain : Index → Set X
  compact : ∀ i, IsCompact (domain i)
  subset : ∀ i, domain i ⊆ C ∩ V (source i)
  covers : C ⊆ ⋃ i, domain i

attribute [instance] CompactCoverCore.finite

theorem exists_compactCoverCore (C : Set X) (hC : IsCompact C)
    (V : J → Set X) (hV : ∀ j, IsOpen (V j)) (hcover : C ⊆ ⋃ j, V j) :
    Nonempty (CompactCoverCore C V) := by
  classical
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  choose j hj using fun x : C => mem_iUnion.mp (hcover x.property)
  have hloc (x : C) : ∃ K : Set C, K ∈ 𝓝 x ∧ IsClosed K ∧ K ⊆ Subtype.val ⁻¹' V (j x) :=
    exists_mem_nhds_isClosed_subset ((hV (j x)).preimage continuous_subtype_val |>.mem_nhds (hj x))
  choose K hKn hKc hKV using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : C => interior (K x))
    (fun _ => isOpen_interior) (by
      intro x _
      exact mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hKn x)⟩)
  refine ⟨{
    Index := ↥t
    source := fun i => j i.val
    domain := fun i => Subtype.val '' K i.val
    compact := fun i => (hKc i.val).isCompact.image continuous_subtype_val
    subset := ?_
    covers := ?_ }⟩
  · intro i y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x.property, hKV i.val hx⟩
  · intro x hx
    obtain ⟨i, hit, hi⟩ := mem_iUnion₂.mp (ht (mem_univ (⟨x, hx⟩ : C)))
    exact mem_iUnion.mpr ⟨⟨i, hit⟩, ⟨⟨x, hx⟩, interior_subset hi, rfl⟩⟩

namespace CompactCoverCore
variable {C : Set X} {V : J → Set X} (Q : CompactCoverCore C V)

theorem extend_bound (τ : J → J → X → ℂ)
    (hunit : ∀ j k x, x ∈ C ∩ V j → x ∈ C ∩ V k → ‖τ j k x‖ = 1)
    (a : J → X → ℂ) (M B : ℝ)
    (hcore : ∀ i x, x ∈ Q.domain i → ‖a (Q.source i) x‖ ≤ M)
    (hδ : ∀ j k x, x ∈ C ∩ V j → x ∈ C ∩ V k → ‖scalarCoboundary τ a j k x‖ ≤ B) :
    ScalarCechBound C V a (M + B) := by
  intro j x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (Q.covers hx.1)
  have hxi := Q.subset i hi
  calc
    ‖a j x‖ = ‖τ j (Q.source i) x * a (Q.source i) x - scalarCoboundary τ a j (Q.source i) x‖ := by
      congr 1; simp only [scalarCoboundary]; ring
    _ ≤ ‖τ j (Q.source i) x * a (Q.source i) x‖ + ‖scalarCoboundary τ a j (Q.source i) x‖ :=
      norm_sub_le _ _
    _ = ‖a (Q.source i) x‖ + ‖scalarCoboundary τ a j (Q.source i) x‖ := by
      rw [norm_mul, hunit j (Q.source i) x hx hxi, one_mul]
    _ ≤ M + B := add_le_add (hcore i x hi) (hδ j (Q.source i) x hx hxi)

include Q in
theorem bounded_primitive (τ : J → J → X → ℂ)
    (hunit : ∀ j k x, x ∈ C ∩ V j → x ∈ C ∩ V k → ‖τ j k x‖ = 1)
    (g : J → J → X → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hg : ∀ j k x, x ∈ C ∩ V j → x ∈ C ∩ V k → ‖g j k x‖ ≤ B)
    (a : J → X → ℂ) (ha : FunctionCechPrimitive (E := ℂ × ℂ) C V τ g a) :
    ∃ M : ℝ, 0 ≤ M ∧ ScalarCechBound C V a M := by
  classical
  have hlocal (i : Q.Index) : ∃ b : ℝ, ∀ x ∈ Q.domain i, ‖a (Q.source i) x‖ ≤ b :=
    (Q.compact i).exists_bound_of_continuousOn
      ((locallyHolomorphic_continuousOn (ha.1 (Q.source i))).mono (Q.subset i))
  choose b hb using hlocal
  let M := ∑ i : Q.Index, max 0 (b i)
  have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ => le_max_left _ _)
  refine ⟨M + B, add_nonneg hM hB, Q.extend_bound τ hunit a M B ?_ ?_⟩
  · intro i x hx
    exact (hb i x hx).trans ((le_max_right _ _).trans
      (Finset.single_le_sum (fun i _ => le_max_left 0 (b i)) (Finset.mem_univ i)))
  · intro j k x hxj hxk
    change ‖τ j k x * a k x - a j x‖ ≤ B
    rw [ha.2 j k x hxj hxk]
    exact hg j k x hxj hxk

end CompactCoverCore

theorem FunctionCechPrimitive.const_mul {C : Set X} {V : J → Set X}
    {τ g : J → J → X → ℂ} {a : J → X → ℂ}
    (ha : FunctionCechPrimitive (E := ℂ × ℂ) C V τ g a) (z : ℂ) :
    FunctionCechPrimitive (E := ℂ × ℂ) C V τ (fun j k x => z * g j k x) (fun j x => z * a j x) := by
  refine ⟨fun j => (ha.1 j).const_mul _ z, ?_⟩
  intro j k x hxj hxk
  calc
    τ j k x * (z * a k x) - z * a j x = z * (τ j k x * a k x - a j x) := by ring
    _ = z * g j k x := by rw [ha.2 j k x hxj hxk]

end
end Ueda
