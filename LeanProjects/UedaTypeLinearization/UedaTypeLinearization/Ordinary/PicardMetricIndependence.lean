module

public import UedaTypeLinearization.Ordinary.PicardDiophantine

/-! Independence of ordinary Euclidean Picard metrics is proved using
continuous group maps, the existing Lie exponential input, and compactness. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Ordinary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option Elab.async false

theorem diophantine_of_distance_lower {G H : Type*} [Monoid G] [Monoid H]
    [PseudoMetricSpace G] [PseudoMetricSpace H] (f : G →* H)
    (c : ℝ) (hc : 0 < c) (hb : ∀ x, c * dist 1 x ≤ dist 1 (f x))
    {x : G} (hx : IsDiophantine x) : IsDiophantine (f x) := by
  obtain ⟨a, alpha, ha, halpha, hl⟩ := hx
  refine ⟨c * a, alpha, mul_pos hc ha, halpha, ?_⟩
  intro n hn
  calc
    c * a * (n : ℝ) ^ (-alpha) = c * (a * (n : ℝ) ^ (-alpha)) := mul_assoc _ _ _
    _ ≤ c * dist 1 (x ^ n) := mul_le_mul_of_nonneg_left (hl n hn) hc.le
    _ ≤ dist 1 ((f x) ^ n) := (hb (x ^ n)).trans_eq (congrArg (dist 1) (map_pow f x n))

variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  {C : Set X} {P : PicardTheory C} {d e : EuclideanPicardMetric P}

namespace FullEuclideanCover
variable (F : FullEuclideanCover P d) (G : FullEuclideanCover P e)

theorem continuous_classEquiv :
    @Continuous _ _ F.sourceMetric.metric.toUniformSpace.toTopologicalSpace
      (unitaryTopology P) F.classEquiv := by
  letI := F.sourceMetric.metric
  letI := d.metric
  have h : Continuous F.classEquiv := F.isometry.continuous
  exact (congrArg (fun t : TopologicalSpace P.UnitaryClass =>
    @Continuous _ _ (inferInstance : TopologicalSpace (Flat.Class (F.cover.center C))) t F.classEquiv)
      d.natural_topology).mp h

theorem continuous_classEquiv_symm :
    @Continuous _ _ (unitaryTopology P)
      F.sourceMetric.metric.toUniformSpace.toTopologicalSpace F.classEquiv.symm := by
  letI := F.sourceMetric.metric
  letI := d.metric
  have h : Continuous F.classEquiv.symm := F.isometryEquiv.symm.continuous
  exact (congrArg (fun t : TopologicalSpace P.UnitaryClass =>
    @Continuous _ _ t (inferInstance : TopologicalSpace (Flat.Class (F.cover.center C))) F.classEquiv.symm)
      d.natural_topology).mp h

def between : Flat.Class (F.cover.center C) →* Flat.Class (G.cover.center C) :=
  G.classEquiv.symm.toMonoidHom.comp F.classEquiv.toMonoidHom

theorem between_continuous : letI := F.sourceMetric.metric; letI := G.sourceMetric.metric
    Continuous (F.between G) := by
  letI := F.sourceMetric.metric
  letI := G.sourceMetric.metric
  letI : TopologicalSpace P.UnitaryClass := unitaryTopology P
  exact G.continuous_classEquiv_symm.comp F.continuous_classEquiv

theorem between_injective : Function.Injective (F.between G) :=
  G.classEquiv.symm.injective.comp F.classEquiv.injective

theorem between_apply (x : Flat.Class (F.cover.center C)) :
    G.classEquiv (F.between G x) = F.classEquiv x := G.classEquiv.apply_symm_apply _

theorem between_reverse (x : Flat.Class (F.cover.center C)) :
    G.between F (F.between G x) = x := by
  change F.classEquiv.symm (G.classEquiv (G.classEquiv.symm (F.classEquiv x))) = x
  rw [MulEquiv.apply_symm_apply, MulEquiv.symm_apply_apply]

theorem diophantine_between (hLie : Background.FlatHomExponential)
    (x : Flat.Class (F.cover.center C)) :
    letI := F.sourceMetric.metric; letI := G.sourceMetric.metric
    IsDiophantine x → IsDiophantine (F.between G x) := by
  letI := F.sourceMetric.metric
  letI := G.sourceMetric.metric
  letI := F.sourceMetric.compact
  obtain ⟨Q⟩ := hLie C C F.cover.Index G.cover.Index (F.cover.center C) (G.cover.center C)
    F.sourceMetric G.sourceMetric (F.between G) (F.between_continuous G)
  obtain ⟨c, R, hc, _, hb, _⟩ := Q.distance_comparison (F.between_continuous G) (F.between_injective G)
  exact diophantine_of_distance_lower _ c hc hb

theorem diophantine_between_iff (hLie : Background.FlatHomExponential)
    (x : Flat.Class (F.cover.center C)) :
    letI := F.sourceMetric.metric; letI := G.sourceMetric.metric
    IsDiophantine x ↔ IsDiophantine (F.between G x) := by
  letI := F.sourceMetric.metric
  letI := G.sourceMetric.metric
  constructor
  · exact F.diophantine_between G hLie x
  · intro hx
    have h := G.diophantine_between F hLie (F.between G x) hx
    rw [F.between_reverse G] at h
    exact h

include F G in
theorem metric_independent (hLie : Background.FlatHomExponential) (L : P.UnitaryClass) :
    (letI := d.metric; IsDiophantine L) ↔ (letI := e.metric; IsDiophantine L) := by
  have hf := F.diophantine_iff (F.classEquiv.symm L)
  have hg := G.diophantine_iff (F.between G (F.classEquiv.symm L))
  rw [F.classEquiv.apply_symm_apply] at hf
  rw [F.between_apply G, F.classEquiv.apply_symm_apply] at hg
  exact hf.trans ((F.diophantine_between_iff G hLie _).trans hg.symm)

end FullEuclideanCover
end
end Ueda.Ordinary
