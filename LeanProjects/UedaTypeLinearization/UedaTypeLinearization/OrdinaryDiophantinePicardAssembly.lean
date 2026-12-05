module

public import UedaTypeLinearization.Ordinary.PicardMetricIndependence

/-! Ordinary Picard Diophantine hypotheses produce actual normal-sheaf
presentations with the exact lower bound required by the analytic construction. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Ordinary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option Elab.async false

theorem IsDiophantine.pow_ne_one {G : Type*} [Monoid G] [PseudoMetricSpace G]
    {x : G} (h : IsDiophantine x) (m : ℕ) (hm : 0 < m) : x ^ m ≠ 1 := by
  intro he
  obtain ⟨c, alpha, hc, _, hl⟩ := h
  have hb := hl m hm
  rw [he, dist_self] at hb
  exact (not_lt_of_ge hb) (mul_pos hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _))

variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  {C : Set X} (P : PicardTheory C)
  (hmax : Background.CompactReducedNormRigidity X)
  (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
  (hEuclidean : Background.UnitaryPicardEuclideanPresentation X)

def fullEuclideanCover (d : EuclideanPicardMetric P) : FullEuclideanCover P d :=
  (hEuclidean C hC hcompact P
    (fun _ V hV hc => P.toUnitary_injective hmax hC hcompact V hV hc) d).some

include hmax hC hcompact hEuclidean in
theorem ordinary_diophantine_metric_independent (hLie : Background.FlatHomExponential)
    (d e : EuclideanPicardMetric P) (L : P.UnitaryClass) :
    (letI := d.metric; IsDiophantine L) ↔ (letI := e.metric; IsDiophantine L) :=
  (fullEuclideanCover P hmax hC hcompact hEuclidean d).metric_independent
    (fullEuclideanCover P hmax hC hcompact hEuclidean e) hLie L

variable {hC}
  {hCartier : Background.ReducedCurveLocalEquations X}
  {hReduced : Background.ReducedCurveGeneratorsReduced X}
  {N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C)}
  (A : Geometry.ManuscriptNormalPresentation C hC hCartier hReduced N)

include hmax hcompact hEuclidean in
theorem exists_diophantine_normal_presentation
    (hflat : manuscriptNormalClass A ∈ P.unitary) (d : EuclideanPicardMetric P)
    (hD : letI := d.metric; IsDiophantine (⟨manuscriptNormalClass A, hflat⟩ : P.UnitaryClass)) :
    ∃ (R : Type) (_ : Fintype R) (V : R → Set X) (hV : ∀ r, IsOpen (V r))
      (T : Conormal.UnitarySheafPresentation C V hV (Conormal.normalModuleSheaf (E := ℂ × ℂ) C))
      (Q : Flat.EuclideanClassMetric (fun r => (Subtype.val : C → X) ⁻¹' V r))
      (c alpha : ℝ), 0 < c ∧ 0 < alpha ∧
        (letI := Q.metric
          ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ (-alpha) ≤ Main.powerDistance (Flat.classOf _ T.transition) n) := by
  let F := fullEuclideanCover P hmax hC hcompact hEuclidean d
  let L := normalLine C hC hCartier hReduced
  have hf : classOf C L ∈ P.unitary := (manuscriptNormalClass_eq A) ▸ hflat
  have he : (⟨classOf C L, hf⟩ : P.UnitaryClass) = ⟨manuscriptNormalClass A, hflat⟩ :=
    Subtype.ext (manuscriptNormalClass_eq A).symm
  have hd : letI := d.metric; IsDiophantine (⟨classOf C L, hf⟩ : P.UnitaryClass) := by
    letI := d.metric
    exact (congrArg IsDiophantine he).mpr hD
  obtain ⟨T, c, alpha, hc, ha, hl⟩ := F.exists_diophantine_presentation L hf hd
  exact ⟨F.cover.Index, F.finite, F.cover.domain, F.cover.isOpen, T, F.sourceMetric,
    c, alpha, hc, ha, hl⟩

end
end Ueda.Ordinary
