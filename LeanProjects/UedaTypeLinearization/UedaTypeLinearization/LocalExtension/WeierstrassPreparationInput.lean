module

public import UedaTypeLinearization.LocalExtension.ReducedPlaneEquation
public import UedaTypeLinearization.LocalExtension.ResultantCertificate

/-!
# Registered classical preparation inputs, with an explicit interface

Round11: NEW, UNCOMPILED at delivery.

Two transparent propositions are accepted as EXPLICIT ARGUMENTS, not global
axioms. They specialize classical background to a complex plane at the origin:
BG-002-PREP is ordinary Weierstrass preparation after an invertible linear
change of coordinates, on a polydisc contained in a prescribed neighborhood.
BG-002-RED-SIMPLE is the standard generic-simple-fibre corollary for a reduced
Weierstrass polynomial. Its source derivation uses factorization of analytic
germs, Gauss's lemma, and characteristic zero; it is not claimed to be a
verbatim standalone theorem in the cited text. See BG002_FORMAL_REGISTER.md.

Neither proposition contains a root bound, an extension operator, a common
transverse width, a covering condition, or a main-theorem conclusion.
-/

@[expose] public section

open Set Metric Polynomial Filter
open scoped Topology

namespace Ueda.Extension

noncomputable section

/-- Ordinary preparation data. This contains ONLY the classical local
factorization; notably it contains neither a resultant assumption nor a
same-domain bounded extension/collar assertion. -/
structure PlanePreparation (s : ℂ × ℂ → ℂ) (Ω : Set (ℂ × ℂ)) where
  coordinateChange : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ)
  degree : ℕ
  degree_pos : 0 < degree
  baseRadius : ℝ
  fiberRadius : ℝ
  baseRadius_pos : 0 < baseRadius
  fiberRadius_pos : 0 < fiberRadius
  coefficient : ℂ → ℕ → ℂ
  unit : ℂ × ℂ → ℂ
  mapsTo : MapsTo coordinateChange (planePolydisc baseRadius fiberRadius) Ω
  coefficient_analytic : ∀ i < degree + 1,
    AnalyticOnNhd ℂ (fun x => coefficient x i) (ball 0 baseRadius)
  leading_one : ∀ x ∈ ball (0 : ℂ) baseRadius, coefficient x degree = 1
  lower_zero : ∀ i < degree, coefficient 0 i = 0
  unit_analytic : AnalyticOnNhd ℂ unit (planePolydisc baseRadius fiberRadius)
  unit_nonzero : ∀ z ∈ planePolydisc baseRadius fiberRadius, unit z ≠ 0
  factorization : ∀ z ∈ planePolydisc baseRadius fiberRadius,
    s (coordinateChange z) =
      unit z * (coefficientPolynomial coefficient (degree + 1) z.1).eval z.2

end
end Ueda.Extension

namespace Ueda.Background

/-- BG-002-PREP. Accepted ordinary Weierstrass preparation, specialized to C².
The input equation is nonzero AS A GERM, not necessarily nonzero at the point.
The result can be placed inside the prescribed neighborhood. No estimates or
reducedness/generic separability are smuggled into its output. -/
def PlaneWeierstrassPreparation : Prop :=
  ∀ (Ω : Set (ℂ × ℂ)), IsOpen Ω → (0 : ℂ × ℂ) ∈ Ω →
    ∀ (s : ℂ × ℂ → ℂ), AnalyticOnNhd ℂ s Ω → s 0 = 0 →
      (¬ (∀ᶠ z in 𝓝 (0 : ℂ × ℂ), s z = 0)) →
      Nonempty (Extension.PlanePreparation s Ω)

/-- BG-002-RED-SIMPLE. Standard squarefree-Weierstrass corollary, in a deliberately
weak generic form: arbitrarily near zero there are simple fibres. This is NOT
a chosen punctured radius or a uniform separation estimate. The zero fibre
itself may have multiple roots. Accepted statement; no proof is supplied here.

`NoRepeatedAnalyticFactorAt` is the concrete squarefree equation-germ model.
The bridge to the actual fixed-size resultant is proved below. -/
def ReducedWeierstrassSimpleFibres : Prop :=
  ∀ (c : ℂ → ℕ → ℂ) (κ : ℕ), 0 < κ → ∀ R : ℝ, 0 < R →
    (∀ i < κ + 1, AnalyticOnNhd ℂ (fun x => c x i) (ball 0 R)) →
    (∀ x ∈ ball (0 : ℂ) R, c x κ = 1) →
    (∀ i < κ, c 0 i = 0) →
    Extension.NoRepeatedAnalyticFactorAt
      (fun z : ℂ × ℂ => (Extension.coefficientPolynomial c (κ + 1) z.1).eval z.2) 0 →
    ∃ᶠ x in 𝓝 (0 : ℂ), (Extension.coefficientPolynomial c (κ + 1) x).Separable

end Ueda.Background

namespace Ueda.Extension

noncomputable section

/-- Supply the nonzero-germ input of ordinary preparation from the concrete
reduced-equation condition, rather than adding it to the final theorem. -/
theorem exists_planePreparation_of_reduced
    (hPrep : Ueda.Background.PlaneWeierstrassPreparation)
    (Ω : Set (ℂ × ℂ)) (hΩ : IsOpen Ω) (h0 : (0 : ℂ × ℂ) ∈ Ω)
    (s : ℂ × ℂ → ℂ) (hs : AnalyticOnNhd ℂ s Ω) (hs0 : s 0 = 0)
    (hred : NoRepeatedAnalyticFactorAt s 0) :
    Nonempty (PlanePreparation s Ω) :=
  hPrep Ω hΩ h0 s hs hs0 hred.not_eventually_zero

namespace PlanePreparation

variable {s : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)}

/-- The original defining function is preserved under coordinates; it is not
replaced by P or by a rescaled equation when constructing transverse maps. -/
theorem equation_analytic (Q : PlanePreparation s Ω)
    (hs : AnalyticOnNhd ℂ s Ω) :
    AnalyticOnNhd ℂ (fun z => s (Q.coordinateChange z))
      (planePolydisc Q.baseRadius Q.fiberRadius) :=
  hs.comp (Q.coordinateChange.analyticOnNhd _) Q.mapsTo

/-- Reducedness is transported through the actual coordinate change and
factorization. The unit's inverse is not needed for this direction. -/
theorem prepared_polynomial_reduced (Q : PlanePreparation s Ω)
    (hred : NoRepeatedAnalyticFactorAt s 0) :
    NoRepeatedAnalyticFactorAt
      (fun z : ℂ × ℂ => (coefficientPolynomial Q.coefficient (Q.degree + 1) z.1).eval z.2)
      0 := by
  have h0 : (0 : ℂ × ℂ) ∈ planePolydisc Q.baseRadius Q.fiberRadius :=
    ⟨mem_ball_self Q.baseRadius_pos, mem_ball_self Q.fiberRadius_pos⟩
  apply (hred.comp_linearEquiv Q.coordinateChange).of_analytic_factor
    (Q.unit_analytic 0 h0)
  filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds h0] with z hz
  exact Q.factorization z hz

/-- Obtain the actual coefficient determinant's nonzero germ from the weak
classical generic-fibre fact. No hypothesis d(0) ≠ 0 is introduced. -/
theorem resultant_not_zero_germ (Q : PlanePreparation s Ω)
    (hSimple : Ueda.Background.ReducedWeierstrassSimpleFibres)
    (hred : NoRepeatedAnalyticFactorAt s 0) :
    ¬ (∀ᶠ x in 𝓝 (0 : ℂ), coefficientResultant Q.coefficient Q.degree x = 0) := by
  have hf := hSimple Q.coefficient Q.degree Q.degree_pos Q.baseRadius Q.baseRadius_pos
    Q.coefficient_analytic Q.leading_one Q.lower_zero (Q.prepared_polynomial_reduced hred)
  intro hz
  apply hf
  filter_upwards [hz, isOpen_ball.mem_nhds (mem_ball_self Q.baseRadius_pos)] with x hx hxR
  intro hsep
  exact ((coefficientResultant_ne_zero_iff_separable Q.coefficient Q.degree
    Q.degree_pos x (Q.leading_one x hxR)).mpr hsep) hx

end PlanePreparation

end
end Ueda.Extension
