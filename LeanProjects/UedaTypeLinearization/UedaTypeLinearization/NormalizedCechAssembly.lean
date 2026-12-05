module

public import UedaTypeLinearization.CoverConstruction.FixedCechEstimate
public import UedaTypeLinearization.CoverConstruction.CompactDistanceComparison
public import UedaTypeLinearization.CoverConstruction.FlatCocyclePullback
public import UedaTypeLinearization.Background.FlatLieGeometry

/-! The same prescribed-frame cover now supplies the fixed-bundle estimates.
Only ordinary ambient Montel enters this analytic construction. -/

@[expose] public section
open Set
open scoped Manifold ContDiff
namespace Ueda.Geometry
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X Λ J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {C : Set X} {p : J → X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a))}
  {A : Conormal.FramedAuxiliaryCover C p V hV frames K}

namespace FramedMixedCover
variable (G : FramedMixedCover A)

theorem coverMontel (hMontel : Background.SurfaceMontel X) : CoverMontel C G.domain :=
  coverMontel_of_bounded_extension hMontel C G.domain G.isOpen G.compact_closure
    G.family.traced.family.bound (zero_le_one.trans G.family.traced.family.one_le_bound)
    (fun i => G.mixed.scalarExtension i)

theorem fixedCechEstimate (hMontel : Background.SurfaceMontel X) (hcompact : IsCompact C)
    (τ : G.Index → G.Index → X → ℂ)
    (hunit : ∀ j k x, x ∈ C ∩ G.domain j → x ∈ C ∩ G.domain k → ‖τ j k x‖ = 1) :
    ∃ k : ℝ, 0 < k ∧ FunctionCechEstimate (E := ℂ × ℂ) C G.domain τ k := by
  obtain ⟨Q⟩ := exists_compactCoverCore C hcompact G.domain G.isOpen G.covers
  exact fixed_cech_estimate_of_montel Q (G.coverMontel hMontel) hunit

def fixedCechConstant (hMontel : Background.SurfaceMontel X) (hcompact : IsCompact C)
    (τ : G.Index → G.Index → X → ℂ)
    (hunit : ∀ j k x, x ∈ C ∩ G.domain j → x ∈ C ∩ G.domain k → ‖τ j k x‖ = 1) : ℝ :=
  (G.fixedCechEstimate hMontel hcompact τ hunit).choose

theorem fixedCechConstant_spec (hMontel : Background.SurfaceMontel X) (hcompact : IsCompact C)
    (τ : G.Index → G.Index → X → ℂ)
    (hunit : ∀ j k x, x ∈ C ∩ G.domain j → x ∈ C ∩ G.domain k → ‖τ j k x‖ = 1) :
    0 < G.fixedCechConstant hMontel hcompact τ hunit ∧
      FunctionCechEstimate (E := ℂ × ℂ) C G.domain τ
        (G.fixedCechConstant hMontel hcompact τ hunit) :=
  (G.fixedCechEstimate hMontel hcompact τ hunit).choose_spec

variable (T : Λ → Λ → X → ℂ)
  (hunit : ∀ a b x, x ∈ V a ∩ V b → ‖T a b x‖ = 1)

include hunit in
theorem inverse_power_unit (r : ℕ) (j k : G.Index) (x : X)
    (hj : x ∈ C ∩ G.domain j) (hk : x ∈ C ∩ G.domain k) :
    ‖(T (G.source j) (G.source k) x)⁻¹ ^ r‖ = 1 := by
  rw [norm_pow, norm_inv, hunit _ _ _ ⟨G.subordinate j hj.2, G.subordinate k hk.2⟩,
    inv_one, one_pow]

def fixedPowerConstants (hMontel : Background.SurfaceMontel X) (hcompact : IsCompact C)
    (m : ℕ) : Fin m → ℝ := fun r =>
  G.fixedCechConstant hMontel hcompact
    (fun j k x => (T (G.source j) (G.source k) x)⁻¹ ^ r.val)
    (G.inverse_power_unit T hunit r.val)

theorem fixedPowerConstants_pos (hMontel : Background.SurfaceMontel X)
    (hcompact : IsCompact C) (m : ℕ) (r : Fin m) :
    0 < G.fixedPowerConstants T hunit hMontel hcompact m r :=
  (G.fixedCechConstant_spec hMontel hcompact _ (G.inverse_power_unit T hunit r.val)).1

/-- Includes r=0, where coercivity is false but the primitive estimate holds. -/
theorem finitePowerEstimates (hMontel : Background.SurfaceMontel X)
    (hcompact : IsCompact C) (m : ℕ) (r : Fin m) :
    FunctionCechEstimate (E := ℂ × ℂ) C G.domain
      (fun j k x => (T (G.source j) (G.source k) x)⁻¹ ^ r.val)
      (G.fixedPowerConstants T hunit hMontel hcompact m r) :=
  (G.fixedCechConstant_spec hMontel hcompact _ (G.inverse_power_unit T hunit r.val)).2

variable (hframe : ∀ a b x (hx : x ∈ C ∩ (V a ∩ V b)),
    (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C x)
      (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({x} : Set X) (T a b x))) •
        (frames b).atPoint ⟨⟨x, hx.1⟩, hx.2.2⟩ 1 =
      (frames a).atPoint ⟨⟨x, hx.1⟩, hx.2.1⟩ 1)

theorem torsionCechPrimitives_of_montel (hMontel : Background.SurfaceMontel X)
    (hcompact : IsCompact C) (m : ℕ) (hm : 0 < m)
    (u : G.Index → ℂ) (hu : ∀ j, ‖u j‖ = 1)
    (htriv : ∀ j k x, x ∈ C ∩ G.domain j → x ∈ C ∩ G.domain k →
      T (G.source j) (G.source k) x ^ m = u j / u k) (n : ℕ) :
    ∀ z B, 0 ≤ B →
      (G.polynomialFrameSheaf T hframe hunit (n + 2)).toOverlapCoordinates.Bounded
        (fun j => C ∩ G.domain j) z B →
      CechCoboundary (TwistedGraded.sectionSheaf C (n + 2))
        (fun j => centerOpen C (G.domain j) (G.isOpen j)) z →
      ∃ b, IsCechPrimitive (TwistedGraded.sectionSheaf C (n + 2))
        (fun j => centerOpen C (G.domain j) (G.isOpen j)) z b ∧
        (G.polynomialFrameSheaf T hframe hunit (n + 2)).toSectionCharts.Bounded b
          (Main.torsionK m hm (G.fixedPowerConstants T hunit hMontel hcompact m) n * B) :=
  G.torsionCechPrimitives T hframe hunit m hm u hu htriv _
    (G.finitePowerEstimates T hunit hMontel hcompact m) n

def fixedTorsionCorrectionControl (hMontel : Background.SurfaceMontel X)
    (hcompact : IsCompact C) (m : ℕ) (hm : 0 < m) :
    Main.SmallDivisorControl
      (Main.torsionK m hm (G.fixedPowerConstants T hunit hMontel hcompact m))
      (fun _ => G.family.traced.family.bound) :=
  G.torsionCorrectionControl m hm _

theorem normalizedDiscCover (hNormalization : Background.ReducedCurveNormalization X)
    (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C) :
    ∃ N : NormalizedCurve C, Nonempty (NormalizedDiscCover N G.domain) := by
  obtain ⟨N⟩ := hNormalization C hC
  exact ⟨N, exists_normalizedDiscCover N hcompact G.domain G.isOpen G.covers⟩

end FramedMixedCover

variable {I : Type} {U : I → Set X} {N : NormalizedCurve C}

def NormalizedDiscCover.flatRefinement (D : NormalizedDiscCover N U) :
    Flat.Refinement (fun j => (Subtype.val : C → X) ⁻¹' U j)
      (fun l => (D.disc l).domain) where
  map := N.map
  continuous := N.proper.continuous
  index := D.index
  subordinate := D.subordinate

theorem NormalizedDiscCover.flat_injective (D : NormalizedDiscCover N U)
    (hcompact : IsCompact C) (hlocal : CurveLocallyIrreducible C) :
    Function.Injective (D.flatRefinement.pullClass _ _) :=
  D.flatRefinement.pullClass_injective _ _ (N.homeomorph hcompact hlocal)
    (fun _ => rfl) (fun l => (D.disc l).isOpen) D.covers

/-- All quantitative fields are construction outputs. The normalized source,
disc cover and class map are the actual ones already constructed above. -/
structure NormalizedEstimateData (D : NormalizedDiscCover N U) where
  sourceMetric : Flat.EuclideanClassMetric (fun j => (Subtype.val : C → X) ⁻¹' U j)
  targetMetric : Flat.EuclideanClassMetric (fun l => (D.disc l).domain)
  cMetric : ℝ
  diameterBound : ℝ
  KY : ℝ
  cMetric_pos : 0 < cMetric
  diameterBound_pos : 0 < diameterBound
  KY_pos : 0 < KY
  lower : letI := sourceMetric.metric; letI := targetMetric.metric
    ∀ q, cMetric * dist 1 q ≤ dist 1 (D.flatRefinement.pullClass _ _ q)
  upper : letI := sourceMetric.metric
    ∀ q : Flat.Class (fun j => (Subtype.val : C → X) ⁻¹' U j), dist 1 q ≤ diameterBound
  smooth : letI := targetMetric.metric
    ∀ t : Flat.Cocycle (fun l => (D.disc l).domain), Flat.classOf _ t ≠ 1 →
      FunctionCechCoercive (E := ℂ) Set.univ (fun l => (D.disc l).domain)
        (t.toComplex _) (KY / dist 1 (Flat.classOf _ t))

theorem NormalizedDiscCover.construct_estimates_for_metric
    (D : NormalizedDiscCover N U)
    (Q : Flat.EuclideanClassMetric (fun j => (Subtype.val : C → X) ⁻¹' U j))
    (hRiemannMetric : Background.CompactRiemannFlatMetric N.Source)
    (hLie : Background.FlatHomExponential)
    (hUeda : Background.SmoothUniformUeda N.Source)
    (hcompact : IsCompact C) (hconn : IsConnected C) (hlocal : CurveLocallyIrreducible C) :
    ∃ E : NormalizedEstimateData D, E.sourceMetric = Q := by
  obtain ⟨R⟩ := hRiemannMetric (N.compactSpace hcompact) D.Index D.disc D.covers
  letI := Q.metric
  letI := R.metric
  letI := Q.compact
  let P := D.flatRefinement
  have hf : Continuous (P.pullClass _ _) := by
    change @Continuous _ _ Q.metric.toUniformSpace.toTopologicalSpace
      R.metric.toUniformSpace.toTopologicalSpace _
    have hQ : Q.metric.toUniformSpace.toTopologicalSpace = Flat.classTopology _ := Q.natural_topology
    have hR : R.metric.toUniformSpace.toTopologicalSpace = Flat.classTopology _ := R.natural_topology
    rw [hQ, hR]
    exact P.continuous_pullClass _ _
  obtain ⟨L⟩ := hLie C N.Source I D.Index _ _ Q R (P.pullClass _ _) hf
  obtain ⟨c, B, hc, hB, hlo, hhi⟩ := L.distance_comparison hf (D.flat_injective hcompact hlocal)
  obtain ⟨KY, hKY, hs⟩ := hUeda inferInstance inferInstance (N.compactSpace hcompact)
    (N.connectedSpace hcompact hlocal hconn) D.Index D.disc D.covers R
  exact ⟨⟨Q, R, c, B, KY, hc, hB, hKY, hlo, hhi, hs⟩, rfl⟩

theorem NormalizedDiscCover.construct_estimates [Fintype I]
    (D : NormalizedDiscCover N U)
    (hCurveMetric : Background.CompactCurveFlatMetric X)
    (hRiemannMetric : Background.CompactRiemannFlatMetric N.Source)
    (hLie : Background.FlatHomExponential)
    (hUeda : Background.SmoothUniformUeda N.Source)
    (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (hconn : IsConnected C) (hlocal : CurveLocallyIrreducible C)
    (hU : ∀ j, IsOpen (U j)) (hcover : C ⊆ ⋃ j, U j) :
    Nonempty (NormalizedEstimateData D) := by
  obtain ⟨Q⟩ := hCurveMetric C hC hcompact I U hU hcover
  obtain ⟨E, _⟩ := D.construct_estimates_for_metric Q hRiemannMetric hLie hUeda
    hcompact hconn hlocal
  exact ⟨E⟩

/-- Extend a centre cocycle only to give it the total-function signature
of the established scalar Cech API. Outside the centre its value is unused. -/
def centerCocycleTransition (t : Flat.Cocycle (fun j => (Subtype.val : C → X) ⁻¹' U j))
    (j k : I) (x : X) : ℂ := by
  classical
  exact if hx : x ∈ C then t.toComplex _ j k ⟨x, hx⟩ else 1

theorem centerCocycleTransition_on
    (t : Flat.Cocycle (fun j => (Subtype.val : C → X) ⁻¹' U j))
    (j k : I) (x : X) (hc : x ∈ C) (hj : x ∈ U j) (hk : x ∈ U k) :
    centerCocycleTransition t j k x =
      (t.val j k ⟨⟨x, hc⟩, hj, hk⟩ : ℂ) := by
  classical
  simp only [centerCocycleTransition, dif_pos hc]
  exact t.toComplex_on _ j k ⟨x, hc⟩ hj hk

theorem NormalizedEstimateData.functionEstimate {D : NormalizedDiscCover N U}
    (Q : NormalizedEstimateData D) (hcompact : IsCompact C)
    (hlocal : CurveLocallyIrreducible C)
    (t : Flat.Cocycle (fun j => (Subtype.val : C → X) ⁻¹' U j))
    (ht : Flat.classOf _ t ≠ 1) :
    letI := Q.sourceMetric.metric
    FunctionCechEstimate (E := ℂ × ℂ) C U (centerCocycleTransition t)
      (Main.transferConstant Q.KY Q.cMetric Q.diameterBound / dist 1 (Flat.classOf _ t)) := by
  letI := Q.sourceMetric.metric
  letI := Q.targetMetric.metric
  let P := D.toPullback
  let f := D.flatRefinement.pullClass _ _
  have hn : Flat.classOf _ (D.flatRefinement.pull _ _ t) ≠ 1 := by
    intro he
    exact ht (D.flat_injective hcompact hlocal (he.trans f.map_one.symm))
  have heq : ∀ l m y, y ∈ Set.univ ∩ P.domain l → y ∈ Set.univ ∩ P.domain m →
      P.transition (centerCocycleTransition t) l m y =
        (D.flatRefinement.pull _ _ t).toComplex _ l m y := by
    intro l m y hl hm
    rw [(D.flatRefinement.pull _ _ t).toComplex_on
      (fun l => (D.disc l).domain) l m y hl.2 hm.2]
    exact centerCocycleTransition_on t _ _ (N.map y).val (N.map y).property
      (D.subordinate l y hl.2) (D.subordinate m y hm.2)
  have hs : FunctionCechCoercive (E := ℂ) Set.univ P.domain
      (P.transition (centerCocycleTransition t))
      (Q.KY / dist 1 (f (Flat.classOf _ t))) := by
    intro a ha B hB hb
    apply Q.smooth _ hn a ha B hB
    intro l m y hl hm
    rw [← heq l m y hl hm]
    exact hb l m y hl hm
  apply P.function_estimate_transfer (centerCocycleTransition t) _ Q.KY Q.cMetric
    Q.diameterBound (dist 1 (Flat.classOf _ t)) (dist 1 (f (Flat.classOf _ t)))
    Q.KY_pos.le Q.cMetric_pos (dist_pos.mpr (Ne.symm ht))
    (Q.lower _) (Q.upper _) hs
  intro j k x hj hk
  rw [centerCocycleTransition_on t j k x hj.1 hj.2 hk.2]
  exact Circle.norm_coe _

namespace FramedMixedCover
variable (G : FramedMixedCover A) (T : Λ → Λ → X → ℂ)
  (hunit : ∀ a b x, x ∈ V a ∩ V b → ‖T a b x‖ = 1)
  (hT : CenterTransitionLaw G.domain (G.matrixTransition T))

/-- The actual prescribed conormal transition, with its locally constant
overlap functions retained. This is not an unrelated parameter group. -/
def flatCocycle : Flat.Cocycle (fun j => (Subtype.val : C → X) ⁻¹' G.domain j) := by
  apply Flat.Cocycle.ofComplex _ (fun j k x => T (G.source j) (G.source k) x.val)
  · intro j k x hj hk
    exact hunit _ _ _ ⟨G.subordinate j hj, G.subordinate k hk⟩
  · intro j k
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro x
    obtain ⟨B, hB, hx, hconst⟩ := hT.locally_constant j k
      ⟨x.val.val, x.val.property, x.property.1, x.property.2⟩
    refine ⟨(fun y => y.val.val) ⁻¹' B,
      hB.preimage (continuous_subtypeVal.comp continuous_subtypeVal), hx, ?_⟩
    intro y hy
    exact congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0)
      (hconst ⟨y.val.val, y.val.property, y.property.1, y.property.2⟩ hy)
  · intro j k l x hj hk hl
    have he := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0)
      (hT.cocycle j k l x hj hk hl)
    simpa [matrixTransition, Matrix.mul_apply] using he

theorem flatCocycle_entry (j k : G.Index)
    (x : ↥(((Subtype.val : C → X) ⁻¹' G.domain j) ∩ (Subtype.val ⁻¹' G.domain k))) :
    ((G.flatCocycle T hunit hT).val j k x : ℂ) = T (G.source j) (G.source k) x.val.val := rfl

/-- The inverse of the prescribed scalar transition cocycle, with exactly
the n+1 power used by the established coefficient-sheaf coordinate law.
Its interpretation as a named Picard class still requires fixing the
frame-versus-coordinate convention; no such convention is hidden here. -/
def correctionClass : Flat.Class (fun j => (Subtype.val : C → X) ⁻¹' G.domain j) :=
  Flat.classOf _ ((G.flatCocycle T hunit hT)⁻¹)

theorem correction_cocycle_transition (n : ℕ) (j k : G.Index) (x : X)
    (hj : x ∈ C ∩ G.domain j) (hk : x ∈ C ∩ G.domain k) :
    RankOne.phase (G.unitaryTransition T hunit j k x) (n + 2) =
      centerCocycleTransition ((G.flatCocycle T hunit hT)⁻¹ ^ (n + 1)) j k x := by
  rw [G.correction_scalar_weight T hunit n j k x ⟨hj.2, hk.2⟩,
    centerCocycleTransition_on _ j k x hj.1 hj.2 hk.2]
  simp only [Subgroup.coe_pow, Subgroup.coe_inv, Pi.pow_apply, Pi.inv_apply,
    LocallyConstant.pow_apply, LocallyConstant.inv_apply, Circle.coe_pow,
    Circle.coe_inv, flatCocycle_entry]

theorem normalizedFunctionEstimate {N : NormalizedCurve C}
    {D : NormalizedDiscCover N G.domain} (Q : NormalizedEstimateData D)
    (hcompact : IsCompact C) (hlocal : CurveLocallyIrreducible C)
    (c alpha : ℝ) (hc : 0 < c)
    (hlower : letI := Q.sourceMetric.metric
      ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ (-alpha) ≤
        Main.powerDistance (G.correctionClass T hunit hT) n) (n : ℕ) :
    letI := Q.sourceMetric.metric
    FunctionCechEstimate (E := ℂ × ℂ) C G.domain
      (fun j k x => RankOne.phase (G.unitaryTransition T hunit j k x) (n + 2))
      (Main.geometricK (G.correctionClass T hunit hT)
        (Main.transferConstant Q.KY Q.cMetric Q.diameterBound) n) := by
  letI := Q.sourceMetric.metric
  have hn : Flat.classOf _ ((G.flatCocycle T hunit hT)⁻¹ ^ (n + 1)) ≠ 1 := by
    rw [map_pow]
    exact Main.diophantine_power_ne_one (G.correctionClass T hunit hT)
      c alpha hc hlower (n + 1) (by omega)
  have hs := (Q.functionEstimate hcompact hlocal _ hn).congr_transition
    (G.correction_cocycle_transition T hunit hT n)
  simpa only [map_pow, Main.geometricK, Main.powerDistance, correctionClass] using hs

variable (hframe : ∀ a b x (hx : x ∈ C ∩ (V a ∩ V b)),
    (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C x)
      (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({x} : Set X) (T a b x))) •
        (frames b).atPoint ⟨⟨x, hx.1⟩, hx.2.2⟩ 1 =
      (frames a).atPoint ⟨⟨x, hx.1⟩, hx.2.1⟩ 1)

theorem normalizedCechPrimitives {N : NormalizedCurve C}
    {D : NormalizedDiscCover N G.domain} (Q : NormalizedEstimateData D)
    (hcompact : IsCompact C) (hlocal : CurveLocallyIrreducible C)
    (c alpha : ℝ) (hc : 0 < c)
    (hlower : letI := Q.sourceMetric.metric
      ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ (-alpha) ≤
        Main.powerDistance (G.correctionClass T hunit hT) n) (n : ℕ) :
    letI := Q.sourceMetric.metric
    ∀ z B, 0 ≤ B →
      (G.polynomialFrameSheaf T hframe hunit (n + 2)).toOverlapCoordinates.Bounded
        (fun j => C ∩ G.domain j) z B →
      CechCoboundary (TwistedGraded.sectionSheaf C (n + 2))
        (fun j => centerOpen C (G.domain j) (G.isOpen j)) z →
      ∃ b, IsCechPrimitive (TwistedGraded.sectionSheaf C (n + 2))
        (fun j => centerOpen C (G.domain j) (G.isOpen j)) z b ∧
        (G.polynomialFrameSheaf T hframe hunit (n + 2)).toSectionCharts.Bounded b
          (Main.geometricK (G.correctionClass T hunit hT)
            (Main.transferConstant Q.KY Q.cMetric Q.diameterBound) n * B) := by
  letI := Q.sourceMetric.metric
  exact G.boundedCechPrimitives T hframe hunit (n + 2) _
    (G.normalizedFunctionEstimate T hunit hT Q hcompact hlocal c alpha hc hlower n)

def normalizedCorrectionControl {N : NormalizedCurve C}
    {D : NormalizedDiscCover N G.domain} (Q : NormalizedEstimateData D)
    (c alpha : ℝ) (hc : 0 < c) (ha : 0 < alpha)
    (hlower : letI := Q.sourceMetric.metric
      ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ (-alpha) ≤
        Main.powerDistance (G.correctionClass T hunit hT) n) :
    letI := Q.sourceMetric.metric
    Main.SmallDivisorControl
      (Main.geometricK (G.correctionClass T hunit hT)
        (Main.transferConstant Q.KY Q.cMetric Q.diameterBound))
      (fun _ => G.family.traced.family.bound) := by
  letI := Q.sourceMetric.metric
  exact G.geometricCorrectionControl (G.correctionClass T hunit hT)
    Q.sourceMetric.invariant Q.KY Q.cMetric Q.diameterBound c alpha Q.KY_pos
    Q.cMetric_pos Q.diameterBound_pos.le hc ha hlower

theorem exists_normalizedEstimateData
    (hNormalization : Background.ReducedCurveNormalization X)
    (hCurveMetric : Background.CompactCurveFlatMetric X)
    (hRiemannMetric : ∀ N : NormalizedCurve C, Background.CompactRiemannFlatMetric N.Source)
    (hLie : Background.FlatHomExponential)
    (hUeda : ∀ N : NormalizedCurve C, Background.SmoothUniformUeda N.Source)
    (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (hconn : IsConnected C) (hlocal : CurveLocallyIrreducible C) :
    ∃ (N : NormalizedCurve C) (D : NormalizedDiscCover N G.domain),
      Nonempty (NormalizedEstimateData D) := by
  obtain ⟨N, ⟨D⟩⟩ := G.normalizedDiscCover hNormalization hC hcompact
  exact ⟨N, D, D.construct_estimates hCurveMetric (hRiemannMetric N) hLie (hUeda N)
    hC hcompact hconn hlocal G.isOpen G.covers⟩

end FramedMixedCover

namespace ConnectedFramedMixedCover
variable (G : ConnectedFramedMixedCover A)

theorem centerSubtype_connected (j : G.cover.Index) :
    IsConnected ((Subtype.val : C → X) ⁻¹' G.cover.domain j) := by
  letI : ConnectedSpace ↥(C ∩ G.cover.domain j) :=
    isConnected_iff_connectedSpace.mp (G.connected j)
  let f : ↥(C ∩ G.cover.domain j) → C := fun x => ⟨x.val, x.property.1⟩
  have hf : Continuous f := continuous_subtypeVal.subtype_mk _
  have he : Set.range f = (Subtype.val : C → X) ⁻¹' G.cover.domain j := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩; exact y.property.2
    · intro hx; exact ⟨⟨x.val, x.property, hx⟩, rfl⟩
  rw [← he]
  exact isConnected_range hf

theorem torsion_frame_gauge (T : Λ → Λ → X → ℂ)
    (hunit : ∀ a b x, x ∈ V a ∩ V b → ‖T a b x‖ = 1)
    (hT : CenterTransitionLaw G.cover.domain (G.cover.matrixTransition T))
    (m : ℕ) (ht : Flat.classOf _ (G.cover.flatCocycle T hunit hT) ^ m = 1) :
    ∃ u : G.cover.Index → ℂ, (∀ j, ‖u j‖ = 1) ∧
      ∀ j k x, x ∈ C ∩ G.cover.domain j → x ∈ C ∩ G.cover.domain k →
        T (G.cover.source j) (G.cover.source k) x ^ m = u j / u k := by
  obtain ⟨u, hu⟩ := Flat.torsion_constant_gauge _ (G.cover.flatCocycle T hunit hT)
    m ht G.centerSubtype_connected
  refine ⟨fun j => (u j : ℂ), fun j => Circle.norm_coe _, ?_⟩
  intro j k x hj hk
  have hh := congrArg ((↑) : Circle → ℂ) (hu j k ⟨⟨x, hj.1⟩, hj.2, hk.2⟩)
  simpa only [Circle.coe_pow, Circle.coe_div, FramedMixedCover.flatCocycle_entry] using hh

theorem torsionCechPrimitives_from_class (T : Λ → Λ → X → ℂ)
    (hunit : ∀ a b x, x ∈ V a ∩ V b → ‖T a b x‖ = 1)
    (hT : CenterTransitionLaw G.cover.domain (G.cover.matrixTransition T))
    (hframe : ∀ a b x (hx : x ∈ C ∩ (V a ∩ V b)),
      (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C x)
        (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({x} : Set X) (T a b x))) •
          (frames b).atPoint ⟨⟨x, hx.1⟩, hx.2.2⟩ 1 =
        (frames a).atPoint ⟨⟨x, hx.1⟩, hx.2.1⟩ 1)
    (hMontel : Background.SurfaceMontel X) (hcompact : IsCompact C)
    (m : ℕ) (hm : 0 < m)
    (ht : Flat.classOf _ (G.cover.flatCocycle T hunit hT) ^ m = 1) (n : ℕ) :
    ∀ z B, 0 ≤ B →
      (G.cover.polynomialFrameSheaf T hframe hunit (n + 2)).toOverlapCoordinates.Bounded
        (fun j => C ∩ G.cover.domain j) z B →
      CechCoboundary (TwistedGraded.sectionSheaf C (n + 2))
        (fun j => centerOpen C (G.cover.domain j) (G.cover.isOpen j)) z →
      ∃ b, IsCechPrimitive (TwistedGraded.sectionSheaf C (n + 2))
        (fun j => centerOpen C (G.cover.domain j) (G.cover.isOpen j)) z b ∧
        (G.cover.polynomialFrameSheaf T hframe hunit (n + 2)).toSectionCharts.Bounded b
          (Main.torsionK m hm (G.cover.fixedPowerConstants T hunit hMontel hcompact m) n * B) := by
  obtain ⟨u, hu, htriv⟩ := G.torsion_frame_gauge T hunit hT m ht
  exact G.cover.torsionCechPrimitives_of_montel T hunit hframe hMontel hcompact
    m hm u hu htriv n

end ConnectedFramedMixedCover

end
end Ueda.Geometry
