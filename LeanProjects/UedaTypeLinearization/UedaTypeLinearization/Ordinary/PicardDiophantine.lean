module

public import UedaTypeLinearization.Ordinary.UnitaryPicardGeometry

/-! Euclidean ordinary Picard distance and cocycle distance agree on a
full presentation. Diophantine constants and actual sheaf classes are preserved. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Ordinary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option Elab.async false

def IsDiophantine {G : Type*} [Monoid G] [PseudoMetricSpace G] (x : G) : Prop :=
  ∃ c alpha : ℝ, 0 < c ∧ 0 < alpha ∧
    ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ (-alpha) ≤ dist 1 (x ^ n)

theorem isometry_power_distance {G H : Type*} [Monoid G] [Monoid H]
    [PseudoMetricSpace G] [PseudoMetricSpace H] (f : G →* H) (hf : Isometry f) (x : G) (n : ℕ) :
    dist 1 ((f x) ^ n) = dist 1 (x ^ n) := by
  rw [← map_pow, ← f.map_one]
  exact hf.dist_eq 1 (x ^ n)

theorem diophantine_isometry_iff {G H : Type*} [Monoid G] [Monoid H]
    [PseudoMetricSpace G] [PseudoMetricSpace H] (f : G →* H) (hf : Isometry f) (x : G) :
    IsDiophantine (f x) ↔ IsDiophantine x := by
  unfold IsDiophantine
  simp only [isometry_power_distance f hf]

variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  {C : Set X} {P : PicardTheory C} {d : EuclideanPicardMetric P}

namespace FullEuclideanCover
variable (F : FullEuclideanCover P d)

def classEquiv : Flat.Class (F.cover.center C) ≃* P.UnitaryClass := by
  letI := F.sourceMetric.metric
  letI := d.metric
  exact MulEquiv.ofBijective (P.toUnitary F.cover.domain F.cover.isOpen F.cover.covers)
    ⟨F.isometry.injective, F.onto⟩

def isometryEquiv : letI := F.sourceMetric.metric; letI := d.metric
    Flat.Class (F.cover.center C) ≃ᵢ P.UnitaryClass := by
  letI := F.sourceMetric.metric
  letI := d.metric
  exact { F.classEquiv.toEquiv with isometry_toFun := F.isometry }

theorem power_distance (x : Flat.Class (F.cover.center C)) (n : ℕ) :
    letI := F.sourceMetric.metric; letI := d.metric
    dist 1 ((F.classEquiv x) ^ n) = Main.powerDistance x n := by
  letI := F.sourceMetric.metric
  letI := d.metric
  exact isometry_power_distance _ F.isometry x n

theorem diophantine_iff (x : Flat.Class (F.cover.center C)) :
    letI := F.sourceMetric.metric; letI := d.metric
    IsDiophantine (F.classEquiv x) ↔ IsDiophantine x := by
  letI := F.sourceMetric.metric
  letI := d.metric
  exact diophantine_isometry_iff _ F.isometry x

theorem lower_bound_iff (x : Flat.Class (F.cover.center C)) (c alpha : ℝ) :
    letI := F.sourceMetric.metric; letI := d.metric
    (∀ n : ℕ, 0 < n → c * (n : ℝ) ^ (-alpha) ≤ dist 1 ((F.classEquiv x) ^ n)) ↔
      (∀ n : ℕ, 0 < n → c * (n : ℝ) ^ (-alpha) ≤ Main.powerDistance x n) := by
  letI := F.sourceMetric.metric
  letI := d.metric
  simp only [F.power_distance]

theorem exists_presentation (L : LineSheaf C) (hflat : classOf C L ∈ P.unitary) :
    ∃ T : Conormal.UnitarySheafPresentation C F.cover.domain F.cover.isOpen L.val,
      F.classEquiv (Flat.classOf _ T.transition) = ⟨classOf C L, hflat⟩ := by
  obtain ⟨x, hx⟩ := F.onto ⟨classOf C L, hflat⟩
  have hs : Function.Surjective (Flat.classOf (F.cover.center C)) := QuotientGroup.mk'_surjective _
  obtain ⟨t, ht⟩ := hs x
  obtain ⟨M, T, rfl⟩ := P.flat_exists F.cover.Index F.cover.domain F.cover.isOpen F.cover.covers t
  have hu : P.toUnitary F.cover.domain F.cover.isOpen F.cover.covers
      (Flat.classOf _ T.transition) = ⟨classOf C L, hflat⟩ :=
    (congrArg (P.toUnitary F.cover.domain F.cover.isOpen F.cover.covers) ht).trans hx
  have he : T.picardClass = classOf C L :=
    (P.flat_represents F.cover.Index F.cover.domain F.cover.isOpen M T).symm.trans
      (congrArg Subtype.val hu)
  obtain ⟨e⟩ := (class_eq_iff_iso C T.lineSheaf L).mp he
  exact ⟨T.transport e, hu⟩

theorem exists_diophantine_presentation (L : LineSheaf C) (hflat : classOf C L ∈ P.unitary)
    (hD : letI := d.metric; IsDiophantine (⟨classOf C L, hflat⟩ : P.UnitaryClass)) :
    ∃ T : Conormal.UnitarySheafPresentation C F.cover.domain F.cover.isOpen L.val,
      ∃ c alpha : ℝ, 0 < c ∧ 0 < alpha ∧
        (letI := F.sourceMetric.metric
          ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ (-alpha) ≤ Main.powerDistance (Flat.classOf _ T.transition) n) := by
  letI := F.sourceMetric.metric
  letI := d.metric
  obtain ⟨T, he⟩ := F.exists_presentation L hflat
  refine ⟨T, ?_⟩
  exact (F.diophantine_iff _).mp ((congrArg IsDiophantine he).mpr hD)

end FullEuclideanCover
end
end Ueda.Ordinary
