module

public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Tactic

/-!
# A concrete reduced local equation and its coordinate invariance

Round11: NEW, UNCOMPILED at delivery.

`NoRepeatedAnalyticFactorAt` is the ordinary no-nonunit-square-factor
criterion, written using actual analytic functions and equality of germs
(eventual equality). It does not encode a prepared cover, a resultant,
a simple-fibre assertion, or an extension operator. In the factorial ring of
holomorphic germs this is the usual squarefree/reduced-equation condition.
The equivalence with an abstract reduced structure-sheaf presentation is not
claimed to have been formalized by merely giving this concrete definition.

All results in this file are proved without external-background parameters.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Ueda.Extension

noncomputable section

/-- There is no nonunit square analytic factor of the equation germ at p.
The local equality, not equality of values at p, is essential. -/
def NoRepeatedAnalyticFactorAt (s : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : Prop :=
  ∀ (g h : ℂ × ℂ → ℂ), AnalyticAt ℂ g p → AnalyticAt ℂ h p →
    (s =ᶠ[𝓝 p] fun z => g z ^ 2 * h z) → g p ≠ 0

/-- The condition depends only on the actual function germ. -/
theorem NoRepeatedAnalyticFactorAt.congr {s t : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hs : NoRepeatedAnalyticFactorAt s p) (hst : s =ᶠ[𝓝 p] t) :
    NoRepeatedAnalyticFactorAt t p := by
  intro g h hg hh hfactor
  exact hs g h hg hh (hst.trans hfactor)

/-- A nonvanishing equation has no nonunit square factor. -/
theorem noRepeatedAnalyticFactorAt_of_value_ne_zero
    {s : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (hs : s p ≠ 0) :
    NoRepeatedAnalyticFactorAt s p := by
  intro g h _ _ hfactor hg0
  have hp := hfactor.self_of_nhds
  apply hs
  simpa only [hg0, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] using hp

/-- The zero germ cannot satisfy the reduced-equation criterion. -/
theorem NoRepeatedAnalyticFactorAt.not_eventually_zero
    {s : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (hs : NoRepeatedAnalyticFactorAt s p) :
    ¬ (∀ᶠ z in 𝓝 p, s z = 0) := by
  intro hzero
  have hg : AnalyticAt ℂ (fun z : ℂ × ℂ => z.2 - p.2) p :=
    analyticAt_snd.sub analyticAt_const
  have hfactor : s =ᶠ[𝓝 p] fun z => (z.2 - p.2) ^ 2 * (0 : ℂ) := by
    filter_upwards [hzero] with z hz
    simpa only [mul_zero] using hz
  have hne := hs (fun z => z.2 - p.2) (fun _ => 0) hg analyticAt_const hfactor
  exact hne (sub_self _)

/-- If an equation is reduced, any analytic factor of it is reduced.
Only the forward multiplication by e is used; its reciprocal is unnecessary. -/
theorem NoRepeatedAnalyticFactorAt.of_analytic_factor
    {s e f : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hs : NoRepeatedAnalyticFactorAt s p) (he : AnalyticAt ℂ e p)
    (hfactor : s =ᶠ[𝓝 p] fun z => e z * f z) :
    NoRepeatedAnalyticFactorAt f p := by
  intro g h hg hh hgh
  apply hs g (fun z => e z * h z) hg (he.mul hh)
  filter_upwards [hfactor, hgh] with z hs hz
  rw [hs, hz]
  ring

/-- Invariance under an actual invertible complex-linear coordinate change.
No reduction/coordinate-invariance principle is assumed as a background. -/
theorem NoRepeatedAnalyticFactorAt.comp_linearEquiv
    {s : ℂ × ℂ → ℂ} (hs : NoRepeatedAnalyticFactorAt s 0)
    (L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ)) :
    NoRepeatedAnalyticFactorAt (fun z => s (L z)) 0 := by
  intro g h hg hh hfactor
  have hg' : AnalyticAt ℂ (fun z => g (L.symm z)) 0 := by
    exact hg.comp_of_eq (L.symm.analyticAt 0) (L.symm.map_zero)
  have hh' : AnalyticAt ℂ (fun z => h (L.symm z)) 0 := by
    exact hh.comp_of_eq (L.symm.analyticAt 0) (L.symm.map_zero)
  have ht : Tendsto L.symm (𝓝 (0 : ℂ × ℂ)) (𝓝 (0 : ℂ × ℂ)) := by
    have hc : ContinuousAt L.symm (0 : ℂ × ℂ) := L.symm.continuous.continuousAt
    simpa only [map_zero] using hc.tendsto
  have hfactor' : s =ᶠ[𝓝 (0 : ℂ × ℂ)]
      fun z => g (L.symm z) ^ 2 * h (L.symm z) := by
    have h := ht.eventually hfactor
    simpa only [Filter.EventuallyEq, L.apply_symm_apply] using h
  have hn := hs (fun z => g (L.symm z)) (fun z => h (L.symm z)) hg' hh' hfactor'
  simpa only [map_zero] using hn

/-- Both directions, so reducedness is not lost by choosing coordinates. -/
theorem noRepeatedAnalyticFactorAt_comp_linearEquiv_iff
    (s : ℂ × ℂ → ℂ) (L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ)) :
    NoRepeatedAnalyticFactorAt (fun z => s (L z)) 0 ↔ NoRepeatedAnalyticFactorAt s 0 := by
  constructor
  · intro h
    simpa only [L.apply_symm_apply] using h.comp_linearEquiv L.symm
  · exact fun h => h.comp_linearEquiv L

/-- A regular defining equation satisfies the concrete reducedness criterion.
This also gives a nonvacuous test model without accepting a background theorem. -/
theorem noRepeatedAnalyticFactorAt_of_vertical_deriv_ne_zero
    (s : ℂ × ℂ → ℂ) (p : ℂ × ℂ)
    (hvertical : deriv (fun t : ℂ => s (p.1, t)) p.2 ≠ 0) :
    NoRepeatedAnalyticFactorAt s p := by
  intro g h hg hh hfactor hg0
  have hpair : AnalyticAt ℂ (fun t : ℂ => (p.1, t)) p.2 :=
    analyticAt_const.prod analyticAt_id
  have hg' := (hg.comp hpair).differentiableAt.hasDerivAt
  have hh' := (hh.comp hpair).differentiableAt.hasDerivAt
  have hd : HasDerivAt (fun t : ℂ => g (p.1, t) ^ 2 * h (p.1, t)) 0 p.2 := by
    simpa [hg0, Pi.mul_def, Pi.pow_def] using (hg'.pow 2).mul hh'
  have he : (fun t : ℂ => s (p.1, t)) =ᶠ[𝓝 p.2]
      fun t => g (p.1, t) ^ 2 * h (p.1, t) :=
    hpair.continuousAt.tendsto.eventually hfactor
  exact hvertical (hd.congr_of_eventuallyEq he).deriv

/-- The equation y, unlike y², is reduced at the origin. -/
theorem noRepeatedAnalyticFactorAt_vertical_coordinate :
    NoRepeatedAnalyticFactorAt (fun z : ℂ × ℂ => z.2) 0 := by
  apply noRepeatedAnalyticFactorAt_of_vertical_deriv_ne_zero
  simpa only [deriv_id''] using (one_ne_zero : (1 : ℂ) ≠ 0)

/-- An explicit nonreduced example. The singleton value at the origin would
not detect the repeated factor, whereas the actual germ condition does. -/
theorem not_noRepeatedAnalyticFactorAt_vertical_square :
    ¬ NoRepeatedAnalyticFactorAt (fun z : ℂ × ℂ => z.2 ^ 2) 0 := by
  intro h
  have hf : (fun z : ℂ × ℂ => z.2 ^ 2) =ᶠ[𝓝 (0 : ℂ × ℂ)]
      fun z => z.2 ^ 2 * (1 : ℂ) := .of_forall (fun _ => (mul_one _).symm)
  exact (h (fun z => z.2) (fun _ => 1) analyticAt_snd analyticAt_const hf) rfl

end
end Ueda.Extension
