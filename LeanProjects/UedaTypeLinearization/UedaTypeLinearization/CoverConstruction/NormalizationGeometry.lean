module

public import UedaTypeLinearization.ConnectedSmallDivisorAssembly
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Maps.Proper.Basic

/-! Classical normalization in dimension one, followed by proved compactness,
homeomorphism in the locally irreducible case and actual finite refinement.
The standard existence statement has no Cech or metric conclusion. -/

@[expose] public section
open Set Filter Metric TopologicalSpace
open scoped Topology Manifold ContDiff
namespace Ueda.Geometry
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

/-- Irreducibility of the actual reduced analytic local ring, not a new
uninterpreted predicate on singular points. -/
def CurveLocallyIrreducible (C : Set X) : Prop :=
  ∀ x ∈ C, (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C x).IsPrime

/-- The dimension-one consequence of ordinary finite normalization.
Finite fibres and the one-branch implication are local normalization facts.
Compactness, connectedness, homeomorphism and covers are not fields. -/
structure NormalizedCurve (C : Set X) where
  Source : Type
  [topology : TopologicalSpace Source]
  [charted : ChartedSpace ℂ Source]
  [manifold : IsManifold 𝓘(ℂ) ∞ Source]
  [hausdorff : T2Space Source]
  map : Source → C
  holomorphic : ContMDiff 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ (fun y => (map y).val)
  proper : IsProperMap map
  surjective : Function.Surjective map
  finite_fibres : ∀ x : C, (map ⁻¹' {x}).Finite
  one_branch : ∀ y z, map y = map z →
    (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (map y).val).IsPrime → y = z

attribute [instance] NormalizedCurve.topology NormalizedCurve.charted
  NormalizedCurve.manifold NormalizedCurve.hausdorff

namespace NormalizedCurve
variable {C : Set X} (N : NormalizedCurve C)

theorem compactSpace (hC : IsCompact C) : CompactSpace N.Source := by
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  apply isCompact_univ_iff.mp
  simpa using N.proper.isCompact_preimage (isCompact_univ : IsCompact (Set.univ : Set C))

theorem injective (hlocal : CurveLocallyIrreducible C) : Function.Injective N.map := by
  intro y z he
  exact N.one_branch y z he (hlocal _ (N.map y).property)

def homeomorph (hC : IsCompact C) (hlocal : CurveLocallyIrreducible C) : N.Source ≃ₜ C := by
  letI := N.compactSpace hC
  exact N.proper.continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective N.map ⟨N.injective hlocal, N.surjective⟩)

@[simp] theorem homeomorph_apply (hC : IsCompact C) (hlocal : CurveLocallyIrreducible C)
    (y : N.Source) : N.homeomorph hC hlocal y = N.map y := rfl

theorem connectedSpace (hC : IsCompact C) (hlocal : CurveLocallyIrreducible C)
    (hconn : IsConnected C) : ConnectedSpace N.Source := by
  letI : ConnectedSpace C := isConnected_iff_connectedSpace.mp hconn
  exact (N.homeomorph hC hlocal).symm.surjective.connectedSpace
    (N.homeomorph hC hlocal).symm.continuous

end NormalizedCurve
end
end Ueda.Geometry

namespace Ueda.Background
open Set
open scoped Manifold ContDiff
/-- ANNS III.2.167 and the standard one-dimensional normalization facts:
a normal curve is a Riemann surface, and its fibres index local branches.
Accepted ordinary background, parameterized explicitly; no global axiom. -/
def ReducedCurveNormalization (X : Type) [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] : Prop :=
  ∀ C : Set X, Geometry.ReducedAnalyticCurve C → Nonempty (Geometry.NormalizedCurve C)
end Ueda.Background

namespace Ueda.Geometry
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ∞ Y]

/-- A coordinate disc, hence a Stein, simply connected trivializing domain.
We retain its actual holomorphic chart instead of assuming Stein covers. -/
structure HolomorphicDisc (Y : Type) [TopologicalSpace Y] [ChartedSpace ℂ Y] where
  chart : OpenPartialHomeomorph Y ℂ
  center : ℂ
  radius : ℝ
  radius_pos : 0 < radius
  ball_target : ball center radius ⊆ chart.target
  forward : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ∞ chart chart.source
  inverse : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ∞ chart.symm chart.target

namespace HolomorphicDisc
def domain (D : HolomorphicDisc Y) : Set Y := D.chart.source ∩ D.chart ⁻¹' ball D.center D.radius
theorem isOpen (D : HolomorphicDisc Y) : IsOpen D.domain := D.chart.isOpen_inter_preimage isOpen_ball

theorem exists_subordinate (y : Y) (U : Set Y) (hU : IsOpen U) (hy : y ∈ U) :
    ∃ D : HolomorphicDisc Y, y ∈ D.domain ∧ D.domain ⊆ U := by
  let e := chartAt ℂ y
  have hsrc : y ∈ e.source := mem_chart_source ℂ y
  have htarget : e y ∈ e.target := e.map_source hsrc
  have hpre : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e y) :=
    (e.symm.isOpen_inter_preimage hU).mem_nhds
      ⟨htarget, by change e.symm (e y) ∈ U; rwa [e.left_inv hsrc]⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hpre
  let D : HolomorphicDisc Y := {
    chart := e
    center := e y
    radius := r
    radius_pos := hr
    ball_target := hball.trans inter_subset_left
    forward := contMDiffOn_chart
    inverse := contMDiffOn_chart_symm
  }
  refine ⟨D, ⟨hsrc, mem_ball_self hr⟩, ?_⟩
  intro z hz
  have hh := (hball hz.2).2
  change e.symm (e z) ∈ U at hh
  rwa [e.left_inv hz.1] at hh
end HolomorphicDisc

variable {X J : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] {C : Set X}

structure NormalizedDiscCover (N : NormalizedCurve C) (V : J → Set X) where
  Index : Type
  [finite : Fintype Index]
  disc : Index → HolomorphicDisc N.Source
  index : Index → J
  subordinate : ∀ i y, y ∈ (disc i).domain → (N.map y).val ∈ V (index i)
  covers : ∀ y, ∃ i, y ∈ (disc i).domain

attribute [instance] NormalizedDiscCover.finite

theorem exists_normalizedDiscCover (N : NormalizedCurve C) (hC : IsCompact C)
    (V : J → Set X) (hV : ∀ j, IsOpen (V j)) (hcover : C ⊆ ⋃ j, V j) :
    Nonempty (NormalizedDiscCover N V) := by
  classical
  letI := N.compactSpace hC
  choose j hj using fun y : N.Source => mem_iUnion.mp (hcover (N.map y).property)
  have hl (y : N.Source) : ∃ D : HolomorphicDisc N.Source,
      y ∈ D.domain ∧ D.domain ⊆ (fun z => (N.map z).val) ⁻¹' V (j y) :=
    HolomorphicDisc.exists_subordinate y _ ((hV (j y)).preimage N.holomorphic.continuous) (hj y)
  choose D hD hsub using hl
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y => (D y).domain)
    (fun y => (D y).isOpen) (by intro y _; exact mem_iUnion.mpr ⟨y, hD y⟩)
  refine ⟨{
    Index := ↥t
    disc := fun i => D i.val
    index := fun i => j i.val
    subordinate := fun i y hy => hsub i.val hy
    covers := ?_ }⟩
  intro y
  obtain ⟨i, hi, hy⟩ := mem_iUnion₂.mp (ht (mem_univ y))
  exact ⟨⟨i, hi⟩, hy⟩

def NormalizedDiscCover.toPullback {N : NormalizedCurve C} {V : J → Set X}
    (D : NormalizedDiscCover N V) :
    HolomorphicCoverPullback (E := ℂ × ℂ) (F := ℂ) (Y := N.Source) (L := D.Index) C V where
  map := fun y => (N.map y).val
  holomorphic := N.holomorphic
  image_center := fun y => (N.map y).property
  onto_center := by
    intro x hx
    obtain ⟨y, hy⟩ := N.surjective ⟨x, hx⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  domain := fun i => (D.disc i).domain
  isOpen := fun i => (D.disc i).isOpen
  covers := D.covers
  index := D.index
  subordinate := D.subordinate

end
end Ueda.Geometry
