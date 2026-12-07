module
public import UedaTypeLinearization.Normalization.BranchOverlaps

/-! The normalization topology is the final topology of the local discs.
Open-overlap proofs make every local disc an open embedding. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace Topology
open scoped Topology Manifold ContDiff
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]
namespace BranchSource
variable {C : Set X} (hC : Geometry.ReducedAnalyticCurve C)

def AllDiscs := (a : BranchSource C hC) × baseDisc 1
instance : TopologicalSpace (AllDiscs hC) :=
  inferInstanceAs (TopologicalSpace ((a : BranchSource C hC) × baseDisc 1))

def allDiscMap (z : AllDiscs hC) : BranchSource C hC := localDisc hC z.1 z.2

instance : TopologicalSpace (BranchSource C hC) :=
  TopologicalSpace.coinduced (allDiscMap hC) inferInstance

theorem isOpen_iff (U : Set (BranchSource C hC)) :
    IsOpen U ↔ ∀ a, IsOpen (localDisc hC a ⁻¹' U) := by
  change IsOpen[TopologicalSpace.coinduced (allDiscMap hC) inferInstance] U ↔ _
  rw [isOpen_coinduced, isOpen_sigma_iff]
  rfl

theorem continuous_localDisc (a : BranchSource C hC) : Continuous (localDisc hC a) := by
  apply continuous_def.mpr
  intro U hU
  exact (isOpen_iff hC U).mp hU a

theorem localDisc_openMap (a : BranchSource C hC) : IsOpenMap (localDisc hC a) := by
  intro V hV
  apply (isOpen_iff hC _).mpr
  intro b
  exact localDisc_overlap_open hC a b V hV

theorem localDisc_openEmbedding (a : BranchSource C hC) : IsOpenEmbedding (localDisc hC a) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_localDisc hC a)
    (localDisc_injective hC a) (localDisc_openMap hC a)

theorem localDisc_range_mem (a : BranchSource C hC) : a ∈ Set.range (localDisc hC a) :=
  ⟨⟨0,mem_ball_self (by norm_num)⟩,localDisc_zero hC a⟩

theorem continuous_point : Continuous (point hC : BranchSource C hC → C) := by
  apply continuous_def.mpr
  intro U hU
  apply (isOpen_iff hC _).mpr
  intro a
  have he : localDisc hC a ⁻¹' (point hC ⁻¹' U) = (curveModel C hC a.1).curveDisc a.2 ⁻¹' U := by
    ext t
    simp only [mem_preimage,point_localDisc]
  rw [he]
  exact hU.preimage ((curveModel C hC a.1).curveDisc_embedding a.2).continuous

theorem point_surjective : Function.Surjective (point hC : BranchSource C hC → C) :=
  fun p => ⟨⟨p,defaultBranch hC p⟩,rfl⟩

theorem point_finite_fibres (p : C) : (point hC ⁻¹' {p}).Finite := by
  apply (Set.finite_range (fun b : (curveModel C hC p).model.BranchImage =>
    (⟨p,b⟩ : BranchSource C hC))).subset
  rintro ⟨q,b⟩ he
  change q = p at he
  subst q
  exact ⟨b,rfl⟩

theorem disjoint_localDiscs_same_center (a b : BranchSource C hC)
    (hp : point hC a = point hC b) (hne : a ≠ b) :
    Disjoint (Set.range (localDisc hC a)) (Set.range (localDisc hC b)) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨t,ht⟩ ⟨u,hu⟩
  exact hne (localDisc_same_center hC a b hp t u (ht.trans hu.symm))

instance [T2Space X] : T2Space (BranchSource C hC) := by
  constructor
  intro a b hab
  by_cases hp : point hC a = point hC b
  · exact ⟨Set.range (localDisc hC a),Set.range (localDisc hC b),
      (localDisc_openMap hC a).isOpen_range, (localDisc_openMap hC b).isOpen_range,
      localDisc_range_mem hC a,localDisc_range_mem hC b,
      disjoint_localDiscs_same_center hC a b hp hab⟩
  · obtain ⟨U,V,hU,hV,ha,hb,hUV⟩ := t2_separation hp
    exact ⟨point hC ⁻¹' U,point hC ⁻¹' V,hU.preimage (continuous_point hC),
      hV.preimage (continuous_point hC),ha,hb,hUV.preimage _⟩

end BranchSource
end
end Ueda.Normalization
