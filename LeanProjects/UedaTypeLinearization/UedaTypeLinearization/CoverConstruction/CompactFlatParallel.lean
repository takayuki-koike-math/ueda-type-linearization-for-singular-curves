module

public import UedaTypeLinearization.CoverConstruction.SubordinatePolynomialEvaluation
public import UedaTypeLinearization.Background.CompactReducedMaximum

/-! Compact-flat parallelism from the classical scalar norm principle.
Local constancy is proved without any connected-overlap assumption.
One constant per chart is asserted only with preconnected centre traces. -/

@[expose] public section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff
namespace Ueda.RankOne
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {X J : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  {C : Set X} {V : J → Set X} {hV : ∀ j, IsOpen (V j)}
  {S : SectionSheaf C} {T : J → J → X → Matrix.unitaryGroup (Fin 1) ℂ} {q : ℕ}
  (F : PolynomialFrameSheaf 𝓘(ℂ, ℂ × ℂ) C V hV S T q)

def globalScalar (σ : S.Section ⊤) (j : J) (x : X) : ℂ :=
  scalarCoefficient q (F.toSectionCharts.coordinates j (S.restrict le_top σ) x)

theorem globalScalar_transition (σ : S.Section ⊤) (j k : J) (x : X)
    (hxj : x ∈ C ∩ V j) (hxk : x ∈ C ∩ V k) :
    globalScalar F σ j x = phase (T j k x) q * globalScalar F σ k x := by
  let U := fun a => centerOpen C (V a) (hV a)
  have hx : x ∈ ambientCenterRegion C (U j ⊓ U k) := by
    dsimp only [U]
    rw [ambientCenterRegion_inf, ambientCenterRegion_centerOpen, ambientCenterRegion_centerOpen]
    exact ⟨hxj, hxk⟩
  have hj := F.restrict j (U j) (U j ⊓ U k) le_rfl inf_le_left (S.restrict le_top σ) hx
  have hk := F.restrict k (U k) (U j ⊓ U k) le_rfl inf_le_right (S.restrict le_top σ) hx
  simp only [S.restrict_comp] at hj hk
  have ht := F.frame j k (U j ⊓ U k) inf_le_left inf_le_right (S.restrict le_top σ) x hx
  rw [hj, hk] at ht
  have he := congrArg (scalarCoefficient q) ht
  change scalarCoefficient q (F.toSectionCharts.coordinates j (S.restrict le_top σ) x) =
    scalarCoefficient q (fischerPolynomialTransport (T j k x)
      (F.toSectionCharts.coordinates k (S.restrict le_top σ) x)) at he
  rw [scalarCoefficient_transport _ _ _ (F.toSectionCharts.homogeneous k _ x hxk)] at he
  exact he

theorem globalScalar_norm (σ : S.Section ⊤) (j k : J) (x : X)
    (hxj : x ∈ C ∩ V j) (hxk : x ∈ C ∩ V k) :
    ‖globalScalar F σ j x‖ = ‖globalScalar F σ k x‖ := by
  rw [globalScalar_transition F σ j k x hxj hxk, norm_mul, phase_norm, one_mul]

theorem globalScalar_locallyConstant
    (hmax : Background.CompactReducedNormRigidity X)
    (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (hcover : C ⊆ ⋃ j, V j) (σ : S.Section ⊤) :
    ∀ j, IsLocallyConstant (fun x : ↥(C ∩ V j) => globalScalar F σ j x) := by
  apply hmax C hC hcompact J V hV hcover (globalScalar F σ)
  · intro j
    exact F.toSectionCharts.holomorphic j (S.restrict le_top σ) 0 (Finsupp.single 0 q)
  · exact globalScalar_norm F σ

theorem constants_of_locallyConstant
    (hconn : ∀ j, IsPreconnected (C ∩ V j))
    (hlc : ∀ σ : S.Section ⊤, ∀ j,
      IsLocallyConstant (fun x : ↥(C ∩ V j) => globalScalar F σ j x)) :
    GlobalParallelSectionConstants 𝓘(ℂ, ℂ × ℂ) V hV S q F := by
  intro σ
  have hex (j : J) : ∃ c : ℂ, ∀ x ∈ C ∩ V j, globalScalar F σ j x = c := by
    letI : PreconnectedSpace ↥(C ∩ V j) := isPreconnected_iff_preconnectedSpace.mp (hconn j)
    obtain ⟨c, hc⟩ := (hlc σ j).exists_eq_const
    exact ⟨c, fun x hx => congrFun hc ⟨x, hx⟩⟩
  choose c hc using hex
  refine ⟨fun j => Transverse.homogeneousPolynomial q (c j), ?_, ?_⟩
  · intro j i d hd
    by_cases he : Finsupp.single (0 : Fin 1) q = d
    · rw [← he, Finsupp.degree_single]
    · exact False.elim (hd (by simp [Transverse.homogeneousPolynomial, MvPolynomial.coeff_monomial, he]))
  · intro j x hx
    rw [homogeneous_reconstruct q _ (F.toSectionCharts.homogeneous j _ x hx)]
    exact congrArg (Transverse.homogeneousPolynomial q) (hc j x hx)

theorem globalParallelConstants
    (hmax : Background.CompactReducedNormRigidity X)
    (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (hcover : C ⊆ ⋃ j, V j) (hconn : ∀ j, IsPreconnected (C ∩ V j)) :
    GlobalParallelSectionConstants 𝓘(ℂ, ℂ × ℂ) V hV S q F :=
  constants_of_locallyConstant F hconn (globalScalar_locallyConstant F hmax hC hcompact hcover)

end
end Ueda.RankOne

