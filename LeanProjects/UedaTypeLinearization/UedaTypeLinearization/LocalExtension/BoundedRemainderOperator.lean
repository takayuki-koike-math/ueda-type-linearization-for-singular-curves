module

public import UedaTypeLinearization.LocalExtension.WeierstrassRadii
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-!
# A continuous linear extension on actual bounded holomorphic functions

Round9 / new and UNCOMPILED at delivery.

The domain consists of bounded continuous functions ON the curve, with the
core's local ambient-holomorphic condition. It is not the space of arbitrary
normalization functions, and values away from the curve are not independent
coordinates. The norm is the actual sup norm inherited from
BoundedContinuousFunction, not a freely declared norm.

An arbitrary choice of the already proved PlaneRemainder outputs is linear
by uniqueness. The uniform Round5 estimate is applied to THAT SAME remainder;
it is not inferred from existence of some other bounded extension. This
constructs a genuine ContinuousLinearMap, with holomorphic polynomial output
on the SAME polydisc. BG-001 remains the only external-background parameter.
-/

@[expose] public section

open Set Metric Polynomial
open scoped BigOperators Topology ContDiff Manifold BoundedContinuousFunction

namespace Ueda.Extension

noncomputable section

/-- Canonical total representative of a function on a subset. Values outside
S are set to zero solely to match the unchanged core interface. -/
def sectionAmbient (S : Set (ℂ × ℂ)) (f : ↥S → ℂ) : ℂ × ℂ → ℂ := by
  classical
  exact fun z => if hz : z ∈ S then f ⟨z, hz⟩ else 0

@[simp] theorem sectionAmbient_apply_mem (S : Set (ℂ × ℂ)) (f : ↥S → ℂ)
    (z : ℂ × ℂ) (hz : z ∈ S) : sectionAmbient S f z = f ⟨z, hz⟩ := by
  simp only [sectionAmbient, dif_pos hz]

@[simp] theorem sectionAmbient_zero (S : Set (ℂ × ℂ)) :
    sectionAmbient S (fun _ => 0) = (fun _ => 0) := by
  funext z
  simp only [sectionAmbient]
  split <;> rfl

theorem sectionAmbient_add (S : Set (ℂ × ℂ)) (f g : ↥S → ℂ) :
    sectionAmbient S (fun z => f z + g z) =
      (fun z => sectionAmbient S f z + sectionAmbient S g z) := by
  funext z
  by_cases hz : z ∈ S <;> simp [sectionAmbient, hz]

theorem sectionAmbient_smul (S : Set (ℂ × ℂ)) (f : ↥S → ℂ) (k : ℂ) :
    sectionAmbient S (fun z => k * f z) = (fun z => k * sectionAmbient S f z) := by
  funext z
  by_cases hz : z ∈ S <;> simp [sectionAmbient, hz]

/-- The local condition is closed under addition on the actual center. -/
theorem locallyHolomorphicOnSubset_add {S : Set (ℂ × ℂ)} {f g : ℂ × ℂ → ℂ}
    (hf : LocallyHolomorphicOnSubset 𝓘(ℂ, ℂ × ℂ) S f)
    (hg : LocallyHolomorphicOnSubset 𝓘(ℂ, ℂ × ℂ) S g) :
    LocallyHolomorphicOnSubset 𝓘(ℂ, ℂ × ℂ) S (fun z => f z + g z) := by
  intro z hz
  obtain ⟨W, hW, hzW, F, hF, hFf⟩ := hf z hz
  obtain ⟨V, hV, hzV, G, hG, hGg⟩ := hg z hz
  refine ⟨W ∩ V, hW.inter hV, ⟨hzW, hzV⟩, fun x => F x + G x,
    (hF.mono inter_subset_left).add (hG.mono inter_subset_right), ?_⟩
  intro x hx
  exact congrArg₂ (fun u v : ℂ => u + v) (hFf ⟨hx.1, hx.2.1⟩) (hGg ⟨hx.1, hx.2.2⟩)

/-- Actual bounded holomorphic functions ON S, with equality on S and the
inherited supremum norm. No completeness of this subspace is asserted. -/
def boundedHolomorphicSections (S : Set (ℂ × ℂ)) : Submodule ℂ (↥S →ᵇ ℂ) where
  carrier := {f | LocallyHolomorphicOnSubset 𝓘(ℂ, ℂ × ℂ) S (sectionAmbient S f)}
  zero_mem' := by
    change LocallyHolomorphicOnSubset 𝓘(ℂ, ℂ × ℂ) S (sectionAmbient S (fun _ => 0))
    rw [sectionAmbient_zero]
    intro x hx
    exact ⟨Set.univ, isOpen_univ, mem_univ x, fun _ => 0, contMDiffOn_const,
      fun _ _ => rfl⟩
  add_mem' := by
    intro f g hf hg
    change LocallyHolomorphicOnSubset 𝓘(ℂ, ℂ × ℂ) S
      (sectionAmbient S (fun z => f z + g z))
    rw [sectionAmbient_add]
    exact locallyHolomorphicOnSubset_add hf hg
  smul_mem' := by
    intro k f hf
    change LocallyHolomorphicOnSubset 𝓘(ℂ, ℂ × ℂ) S
      (sectionAmbient S (fun z => k * f z))
    rw [sectionAmbient_smul]
    exact LocallyHolomorphicOnSubset.const_mul 𝓘(ℂ, ℂ × ℂ) hf k

/-- One uniform bound applies to every actual PlaneRemainder, including
remainders chosen by classical choice. This is stronger than merely knowing
that some (possibly different) extension is bounded. -/
theorem exists_uniform_planeRemainder_bound
    (c : ℂ → ℕ → ℂ) (κ : ℕ) (hκ : 0 < κ)
    (a aPlus b₀ b : ℝ) (ha : 0 < a) (haa : a < aPlus)
    (hb₀ : 0 ≤ b₀) (hbb : b₀ < b)
    (hc : ∀ i < κ + 1, AnalyticOnNhd ℂ (fun x => c x i) (ball 0 aPlus))
    (hsep : ∀ x ∈ ball (0 : ℂ) aPlus, x ≠ 0 →
      (coefficientPolynomial c (κ + 1) x).Separable)
    (hdegree : ∀ x ∈ ball (0 : ℂ) aPlus,
      (coefficientPolynomial c (κ + 1) x).natDegree = κ)
    (hroots : ∀ x ∈ ball (0 : ℂ) aPlus, ∀ y,
      (coefficientPolynomial c (κ + 1) x).eval y = 0 → ‖y‖ ≤ b₀) :
    ∃ D : ℝ, 0 < D ∧ ∀ (f : ℂ × ℂ → ℂ)
      (R : PlaneRemainder (coefficientPolynomial c (κ + 1)) κ a b f)
      (M : ℝ), 0 ≤ M →
      (∀ z ∈ planeCurveSet (coefficientPolynomial c (κ + 1)) a b, ‖f z‖ ≤ M) →
      ∀ z ∈ planePolydisc a b, ‖(R.family z.1).eval z.2‖ ≤ D * M := by
  let r : ℝ := a / 2
  have hr : 0 < r := half_pos ha
  have hra : r < a := half_lt_self ha
  have houter (x : ↥(closedAnnulus r a)) : (x : ℂ) ∈ ball 0 aPlus :=
    mem_ball_zero_iff.mpr (x.property.2.trans_lt haa)
  let d : ↥(closedAnnulus r a) → ℕ → ℂ :=
    fun x i => if i < κ + 1 then c (x : ℂ) i else 0
  have hd : ∀ i, Continuous (fun x => d x i) := by
    intro i
    by_cases hi : i < κ + 1
    · have hci : Continuous (fun x : ↥(closedAnnulus r a) => c (x : ℂ) i) := by
        apply continuous_iff_continuousAt.mpr
        intro x
        exact ((hc i hi) (x : ℂ) (houter x)).continuousAt.comp
          continuous_subtype_val.continuousAt
      simpa only [d, if_pos hi] using hci
    · simpa only [d, if_neg hi] using
        (continuous_const : Continuous (fun _ : ↥(closedAnnulus r a) => (0 : ℂ)))
  have hmodel (x : ↥(closedAnnulus r a)) :
      coefficientPolynomial c (κ + 1) (x : ℂ) = coefficientPolynomial d (κ + 1) x := by
    apply coefficientPolynomial_congr_coefficients
    intro i hi
    simp only [d, if_pos hi]
  have hs : ∀ x, (coefficientPolynomial d (κ + 1) x).Separable := by
    intro x
    rw [← hmodel x]
    apply hsep (x : ℂ) (houter x)
    intro hx0
    have hx := x.property.1
    rw [hx0, norm_zero] at hx
    exact (not_le_of_gt hr) hx
  have hdeg : ∀ x, (coefficientPolynomial d (κ + 1) x).natDegree = κ := by
    intro x
    rw [← hmodel x]
    exact hdegree (x : ℂ) (houter x)
  have hrt : ∀ x y, (coefficientPolynomial d (κ + 1) x).eval y = 0 → ‖y‖ ≤ b₀ := by
    intro x y hy
    rw [← hmodel x] at hy
    exact hroots (x : ℂ) (houter x) y hy
  obtain ⟨D, hD, hbound⟩ := exists_uniform_bound_for_holomorphic_remainders
    r a b₀ b hr hra hb₀ hbb κ (κ + 1) hκ d hd hs hdeg hrt
  refine ⟨D, hD, ?_⟩
  intro f R M hM hfM z hz
  apply hbound R.family M hM
    (fun x hx => R.degree_lt x (mem_ball_zero_iff.mpr hx))
    (remainder_slice_differentiable R.family a b R.holomorphic) _
    z.1 z.2 (mem_ball_zero_iff.mp hz.1) (mem_ball_zero_iff.mp hz.2)
  intro x hx y hy
  have hpoint : ((x : ℂ), y) ∈
      planeCurveSet (coefficientPolynomial c (κ + 1)) a b := by
    refine ⟨⟨mem_ball_zero_iff.mpr hx, mem_ball_zero_iff.mpr ((hrt x y hy).trans_lt hbb)⟩, ?_⟩
    rw [hmodel x]
    exact hy
  have hvalue : (R.family (x : ℂ)).eval y = f ((x : ℂ), y) := R.restrict_eq hpoint
  rw [hvalue]
  exact hfM _ hpoint

/-- This is an actual bounded linear operator, not a structure requiring one.
The output representation certifies holomorphicity on the original domain.
`hStein` supplies only unbounded ordinary extension; linearity is proved by
uniqueness of the remainders, not assumed for the initial extension choice. -/
theorem exists_boundedLinearRemainderOperator
    (hStein : Ueda.Background.PolydiscSteinExtension)
    (c : ℂ → ℕ → ℂ) (κ : ℕ) (hκ : 0 < κ)
    (a aPlus b₀ b : ℝ) (ha : 0 < a) (haa : a < aPlus)
    (hb₀ : 0 ≤ b₀) (hbb : b₀ < b)
    (hc : ∀ i < κ + 1, AnalyticOnNhd ℂ (fun x => c x i) (ball 0 aPlus))
    (hsep : ∀ x ∈ ball (0 : ℂ) aPlus, x ≠ 0 →
      (coefficientPolynomial c (κ + 1) x).Separable)
    (hdegree : ∀ x ∈ ball (0 : ℂ) aPlus,
      (coefficientPolynomial c (κ + 1) x).natDegree = κ)
    (hroots : ∀ x ∈ ball (0 : ℂ) aPlus, ∀ y,
      (coefficientPolynomial c (κ + 1) x).eval y = 0 → ‖y‖ ≤ b₀) :
    ∃ D : ℝ, 0 < D ∧
      ∃ E : ↥(boundedHolomorphicSections
        (planeCurveSet (coefficientPolynomial c (κ + 1)) a b)) →L[ℂ]
          (↥(planePolydisc a b) →ᵇ ℂ),
        ‖E‖ ≤ D ∧
        (∀ f, ∃ R : PlaneRemainder (coefficientPolynomial c (κ + 1)) κ a b
          (sectionAmbient (planeCurveSet (coefficientPolynomial c (κ + 1)) a b) f.val),
          ∀ z : ↥(planePolydisc a b), E f z = (R.family z.val.1).eval z.val.2) ∧
        (∀ f, ∀ z : ↥(planeCurveSet (coefficientPolynomial c (κ + 1)) a b),
          E f ⟨z.val, z.property.1⟩ = f.val z) := by
  classical
  let p := coefficientPolynomial c (κ + 1)
  let S := planeCurveSet p a b
  let V := planePolydisc a b
  let H := ↥(boundedHolomorphicSections S)
  have hinner : ball (0 : ℂ) a ⊆ ball 0 aPlus := ball_subset_ball haa.le
  have hsource (f : H) : LocallyHolomorphicOnSubset 𝓘(ℂ, ℂ × ℂ) S
      (sectionAmbient S f.val) := f.property
  have hex (f : H) : Nonempty (PlaneRemainder p κ a b (sectionAmbient S f.val)) :=
    exists_planeRemainder_of_polydiscStein hStein c κ a b₀ b ha hb₀ hbb
      (fun i hi => (hc i hi).mono hinner)
      (fun x hx y hy => hroots x (hinner hx) y hy) _ (hsource f)
  let R (f : H) : PlaneRemainder p κ a b (sectionAmbient S f.val) := Classical.choice (hex f)
  obtain ⟨D, hD, hbound⟩ := exists_uniform_planeRemainder_bound c κ hκ
    a aPlus b₀ b ha haa hb₀ hbb hc hsep hdegree hroots
  have hRbound (f : H) (z : ↥V) : ‖((R f).family z.val.1).eval z.val.2‖ ≤ D * ‖f‖ := by
    apply hbound _ (R f) ‖f‖ (norm_nonneg f) _ z.val z.property
    intro w hw
    rw [sectionAmbient_apply_mem S f.val w hw]
    exact BoundedContinuousFunction.norm_coe_le_norm f.val ⟨w, hw⟩
  have hRcont (f : H) : Continuous (fun z : ↥V => ((R f).family z.val.1).eval z.val.2) := by
    exact (R f).holomorphic.continuousOn.domRestrict
  let T (f : H) : ↥V →ᵇ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun z : ↥V => ((R f).family z.val.1).eval z.val.2)
      (hRcont f) (D * ‖f‖) (hRbound f)
  have hTbound (f : H) : ‖T f‖ ≤ D * ‖f‖ :=
    (BoundedContinuousFunction.norm_le (mul_nonneg hD.le (norm_nonneg f))).mpr (hRbound f)
  have hthin : interior ({0} : Set ℂ) = ∅ := by simp
  have hs : ∀ x ∈ ball (0 : ℂ) a, x ∉ ({0} : Set ℂ) → (p x).Separable := by
    intro x hx hx0
    exact hsep x (hinner hx) (by simpa only [mem_singleton_iff] using hx0)
  have hdeg : ∀ x ∈ ball (0 : ℂ) a, x ∉ ({0} : Set ℂ) → (p x).natDegree = κ :=
    fun x hx _ => hdegree x (hinner hx)
  have hrt : ∀ x ∈ ball (0 : ℂ) a, ∀ y, (p x).eval y = 0 → ‖y‖ < b :=
    fun x hx y hy => (hroots x (hinner hx) y hy).trans_lt hbb
  let L : H →ₗ[ℂ] (↥V →ᵇ ℂ) := {
    toFun := T
    map_add' := by
      intro f g
      let Q : PlaneRemainder p κ a b
          (fun z => sectionAmbient S f.val z + sectionAmbient S g.val z) :=
        (R (f + g)).changeInput (by
          intro z hz
          change sectionAmbient S (fun w => f.val w + g.val w) z = _
          rw [sectionAmbient_add])
      apply BoundedContinuousFunction.ext
      intro z
      have hp := (R f).add_eq (R g) Q {0} hthin hs hdeg hrt z.property.1
      change ((R (f + g)).family z.val.1).eval z.val.2 =
        ((R f).family z.val.1).eval z.val.2 + ((R g).family z.val.1).eval z.val.2
      simpa only [Q, PlaneRemainder.changeInput, Polynomial.eval_add] using
        congrArg (fun q : ℂ[X] => q.eval z.val.2) hp
    map_smul' := by
      intro k f
      let Q : PlaneRemainder p κ a b (fun z => k * sectionAmbient S f.val z) :=
        (R (k • f)).changeInput (by
          intro z hz
          change sectionAmbient S (fun w => k * f.val w) z = _
          rw [sectionAmbient_smul])
      apply BoundedContinuousFunction.ext
      intro z
      have hp := (R f).smul_eq k Q {0} hthin hs hdeg hrt z.property.1
      change ((R (k • f)).family z.val.1).eval z.val.2 =
        k * ((R f).family z.val.1).eval z.val.2
      simpa only [Q, PlaneRemainder.changeInput, Polynomial.eval_smul, smul_eq_mul] using
        congrArg (fun q : ℂ[X] => q.eval z.val.2) hp
  }
  refine ⟨D, hD, L.mkContinuous D hTbound, L.mkContinuous_norm_le hD.le hTbound, ?_, ?_⟩
  · intro f
    exact ⟨R f, fun _ => rfl⟩
  · intro f z
    change ((R f).family z.val.1).eval z.val.2 = f.val z
    exact ((R f).restrict_eq z.property).trans (sectionAmbient_apply_mem S f.val z.val z.property)


/-- The bounded function supplied by a remainder is locally ambient
holomorphic, so the target may itself be the actual holomorphic subspace. -/
theorem boundedHolomorphicSections_mem_of_remainder
    {p : ℂ → ℂ[X]} {κ : ℕ} {a b : ℝ} {f : ℂ × ℂ → ℂ}
    (R : PlaneRemainder p κ a b f) (g : ↥(planePolydisc a b) →ᵇ ℂ)
    (hg : ∀ z : ↥(planePolydisc a b), g z = (R.family z.val.1).eval z.val.2) :
    g ∈ boundedHolomorphicSections (planePolydisc a b) := by
  intro z hz
  refine ⟨planePolydisc a b, isOpen_ball.prod isOpen_ball, hz,
    fun w => (R.family w.1).eval w.2, R.holomorphic, ?_⟩
  intro w hw
  rw [sectionAmbient_apply_mem _ g w hw.1]
  exact (hg ⟨w, hw.1⟩).symm

/-- Both domain AND codomain are genuine sup-normed spaces of bounded
holomorphic functions on the specified sets. The extension is a bounded
linear right inverse of restriction at every point of the curve. -/
theorem exists_boundedHolomorphicExtensionOperator
    (hStein : Ueda.Background.PolydiscSteinExtension)
    (c : ℂ → ℕ → ℂ) (κ : ℕ) (hκ : 0 < κ)
    (a aPlus b₀ b : ℝ) (ha : 0 < a) (haa : a < aPlus)
    (hb₀ : 0 ≤ b₀) (hbb : b₀ < b)
    (hc : ∀ i < κ + 1, AnalyticOnNhd ℂ (fun x => c x i) (ball 0 aPlus))
    (hsep : ∀ x ∈ ball (0 : ℂ) aPlus, x ≠ 0 →
      (coefficientPolynomial c (κ + 1) x).Separable)
    (hdegree : ∀ x ∈ ball (0 : ℂ) aPlus,
      (coefficientPolynomial c (κ + 1) x).natDegree = κ)
    (hroots : ∀ x ∈ ball (0 : ℂ) aPlus, ∀ y,
      (coefficientPolynomial c (κ + 1) x).eval y = 0 → ‖y‖ ≤ b₀) :
    ∃ D : ℝ, 0 < D ∧
      ∃ E : ↥(boundedHolomorphicSections
        (planeCurveSet (coefficientPolynomial c (κ + 1)) a b)) →L[ℂ]
          ↥(boundedHolomorphicSections (planePolydisc a b)),
        ‖E‖ ≤ D ∧
        ∀ f, ∀ z : ↥(planeCurveSet (coefficientPolynomial c (κ + 1)) a b),
          (E f).val ⟨z.val, z.property.1⟩ = f.val z := by
  obtain ⟨D, hD, E, hED, hrepr, hres⟩ := exists_boundedLinearRemainderOperator
    hStein c κ hκ a aPlus b₀ b ha haa hb₀ hbb hc hsep hdegree hroots
  have hmem : ∀ f, E f ∈ boundedHolomorphicSections (planePolydisc a b) := by
    intro f
    obtain ⟨R, hR⟩ := hrepr f
    exact boundedHolomorphicSections_mem_of_remainder R (E f) hR
  let E' := E.codRestrict (boundedHolomorphicSections (planePolydisc a b)) hmem
  refine ⟨D, hD, E', ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ hD.le
    intro f
    change ‖E f‖ ≤ D * ‖f‖
    exact (E.le_opNorm f).trans (mul_le_mul_of_nonneg_right hED (norm_nonneg f))
  · exact hres

/-- Combined endpoint: prepared coefficient data with an analytic scalar
Bezout certificate determine radii BEFORE all functions and yield a genuine
bounded linear holomorphic extension operator on every smaller polydisc.
The certificate and preparation are still explicit model inputs, not claimed
to have been obtained from an arbitrary reduced curve in this file. -/
theorem exists_boundedLinear_extension_radius_of_prepared_coefficients
    (hStein : Ueda.Background.PolydiscSteinExtension)
    (c : ℂ → ℕ → ℂ) (κ : ℕ) (hκ : 0 < κ)
    (R b : ℝ) (hR : 0 < R) (hb : 0 < b)
    (hc : ∀ i < κ + 1, AnalyticOnNhd ℂ (fun x => c x i) (ball 0 R))
    (htop : ∀ x ∈ ball (0 : ℂ) R, c x κ = 1)
    (hc0 : ∀ i < κ, c 0 i = 0)
    (d : ℂ → ℂ) (hd : AnalyticAt ℂ d 0)
    (hnotzero : ¬ (∀ᶠ x in 𝓝 (0 : ℂ), d x = 0))
    (A B : ℂ → ℂ[X])
    (hbezout : ∀ x ∈ ball (0 : ℂ) R,
      A x * coefficientPolynomial c (κ + 1) x +
        B x * (coefficientPolynomial c (κ + 1) x).derivative = C (d x)) :
    ∃ aPlus : ℝ, 0 < aPlus ∧ aPlus < R ∧
      ∀ a : ℝ, 0 < a → a < aPlus →
        ∃ D : ℝ, 0 < D ∧
          ∃ E : ↥(boundedHolomorphicSections
            (planeCurveSet (coefficientPolynomial c (κ + 1)) a b)) →L[ℂ]
              ↥(boundedHolomorphicSections (planePolydisc a b)),
            ‖E‖ ≤ D ∧
            ∀ f, ∀ z : ↥(planeCurveSet (coefficientPolynomial c (κ + 1)) a b),
              (E f).val ⟨z.val, z.property.1⟩ = f.val z := by
  obtain ⟨aPlus, haPlus, haR, hdegree, hsep, hroots⟩ :=
    exists_prepared_coefficient_radius c κ R hR hc htop hc0 d hd hnotzero A B hbezout
      (b / 2) (half_pos hb)
  refine ⟨aPlus, haPlus, haR, ?_⟩
  intro a ha haa
  apply exists_boundedHolomorphicExtensionOperator hStein c κ hκ
    a aPlus (b / 2) b ha haa (half_pos hb).le (half_lt_self hb)
  · intro i hi
    exact (hc i hi).mono (ball_subset_ball haR.le)
  · intro x hx hx0
    exact hsep x (ball_subset_closedBall hx) hx0
  · intro x hx
    exact hdegree x (ball_subset_closedBall hx)
  · intro x hx y hy
    exact (hroots x (ball_subset_closedBall hx) y hy).le

end
end Ueda.Extension
