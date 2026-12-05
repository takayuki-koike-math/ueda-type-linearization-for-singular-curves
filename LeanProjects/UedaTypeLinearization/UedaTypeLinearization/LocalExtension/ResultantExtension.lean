module

public import UedaTypeLinearization.LocalExtension.ResultantCertificate
public import UedaTypeLinearization.LocalExtension.CompactTransverseInverse
public import UedaTypeLinearization.LocalExtension.BoundedRemainderOperator

/-!
# Bounded linear extension from the actual coefficient resultant

Round10: new, uncompiled scripts. The Round9 operator is reused after its
separate FIX03 repair. The scalar resultant and polynomial Bezout certificates
are constructed, not additional theorem parameters. Reduced preparation and
nonvanishing of the resultant germ are still explicit geometric obligations.
BG-001-POLYDISC is unchanged, and remains the only external-background input.
-/

@[expose] public section

open Set Metric Polynomial Filter
open scoped Topology ContDiff Manifold BoundedContinuousFunction

namespace Ueda.Extension

noncomputable section

/-- The previously constructed operator, without independent analytic scalar
or Bezout inputs. Its radii precede all input functions; D may depend on the
fixed smaller polydisc, never on its function or a correction degree. -/
theorem exists_boundedLinear_extension_radius_of_resultant
    (hStein : Ueda.Background.PolydiscSteinExtension)
    (c : ℂ → ℕ → ℂ) (κ : ℕ) (hκ : 0 < κ)
    (R b : ℝ) (hR : 0 < R) (hb : 0 < b)
    (hc : ∀ i < κ + 1, AnalyticOnNhd ℂ (fun x => c x i) (ball 0 R))
    (htop : ∀ x ∈ ball (0 : ℂ) R, c x κ = 1)
    (hc0 : ∀ i < κ, c 0 i = 0)
    (hresultant : ¬ (∀ᶠ x in 𝓝 (0 : ℂ), coefficientResultant c κ x = 0)) :
    ∃ aPlus : ℝ, 0 < aPlus ∧ aPlus < R ∧
      ∀ a : ℝ, 0 < a → a < aPlus →
        ∃ D : ℝ, 0 < D ∧
          ∃ E : ↥(boundedHolomorphicSections
            (planeCurveSet (coefficientPolynomial c (κ + 1)) a b)) →L[ℂ]
              ↥(boundedHolomorphicSections (planePolydisc a b)),
            ‖E‖ ≤ D ∧
            ∀ f, ∀ z : ↥(planeCurveSet (coefficientPolynomial c (κ + 1)) a b),
              (E f).val ⟨z.val, z.property.1⟩ = f.val z := by
  obtain ⟨A, B, hAB⟩ := exists_scalar_bezout_family_of_coefficients c κ hκ (ball 0 R) htop
  exact exists_boundedLinear_extension_radius_of_prepared_coefficients
    hStein c κ hκ R b hR hb hc htop hc0 (coefficientResultant c κ)
    (analyticOnNhd_coefficientResultant c κ hc 0 (mem_ball_self hR))
    hresultant A B hAB

/-- Transfer the SAME operator and norm bound to the literal zero set of
a prescribed equation s=eP. The equality of subsets is proved, not postulated.
No analytic-ideal generation is inferred merely from equality of zero sets. -/
theorem exists_boundedLinear_extension_radius_of_unit_resultant
    (hStein : Ueda.Background.PolydiscSteinExtension)
    (c : ℂ → ℕ → ℂ) (κ : ℕ) (hκ : 0 < κ)
    (R b : ℝ) (hR : 0 < R) (hb : 0 < b)
    (hc : ∀ i < κ + 1, AnalyticOnNhd ℂ (fun x => c x i) (ball 0 R))
    (htop : ∀ x ∈ ball (0 : ℂ) R, c x κ = 1)
    (hc0 : ∀ i < κ, c 0 i = 0)
    (hresultant : ¬ (∀ᶠ x in 𝓝 (0 : ℂ), coefficientResultant c κ x = 0))
    (s e : ℂ × ℂ → ℂ)
    (he : ∀ z ∈ planePolydisc R b, e z ≠ 0)
    (hs : ∀ z ∈ planePolydisc R b,
      s z = e z * (coefficientPolynomial c (κ + 1) z.1).eval z.2) :
    ∃ aPlus : ℝ, 0 < aPlus ∧ aPlus < R ∧
      ∀ a : ℝ, 0 < a → a < aPlus →
        ∃ D : ℝ, 0 < D ∧
          ∃ E : ↥(boundedHolomorphicSections
            {z | z ∈ planePolydisc a b ∧ s z = 0}) →L[ℂ]
              ↥(boundedHolomorphicSections (planePolydisc a b)),
            ‖E‖ ≤ D ∧
            ∀ f, ∀ z : ↥{z | z ∈ planePolydisc a b ∧ s z = 0},
              (E f).val ⟨z.val, z.property.1⟩ = f.val z := by
  obtain ⟨aPlus, haPlus, haR, hE⟩ :=
    exists_boundedLinear_extension_radius_of_resultant
      hStein c κ hκ R b hR hb hc htop hc0 hresultant
  refine ⟨aPlus, haPlus, haR, ?_⟩
  intro a ha haa
  have hsub : planePolydisc a b ⊆ planePolydisc R b := by
    intro z hz
    exact ⟨ball_subset_ball (haa.trans haR).le hz.1, hz.2⟩
  have hsets := planeCurveSet_eq_unit_factor_zeroSet
    (coefficientPolynomial c (κ + 1)) s e a b
    (fun z hz => he z (hsub hz)) (fun z hz => hs z (hsub hz))
  -- Keep the inclusion proof in the proposition being transported: the
  -- original z.property.1 is not well-typed for an arbitrary replacement S.
  let ExtensionOn : Set (ℂ × ℂ) → Prop := fun S =>
    ∀ hSV : S ⊆ planePolydisc a b,
      ∃ D : ℝ, 0 < D ∧
        ∃ E : ↥(boundedHolomorphicSections S) →L[ℂ]
            ↥(boundedHolomorphicSections (planePolydisc a b)),
          ‖E‖ ≤ D ∧
          ∀ f, ∀ z : ↥S,
            (E f).val ⟨z.val, hSV z.property⟩ = f.val z
  have hsource : ExtensionOn (planeCurveSet (coefficientPolynomial c (κ + 1)) a b) := by
    intro hSV
    exact hE a ha haa
  have htarget : ExtensionOn {z | z ∈ planePolydisc a b ∧ s z = 0} :=
    Eq.mp (congrArg ExtensionOn hsets) hsource
  exact htarget (fun z hz => hz.1)

/-- Combined same-data local output. A single aPlus is chosen BEFORE the
extension inputs. For each smaller extension polydisc, the same model yields
both a bounded linear right inverse of restriction and uniformly wide local
inverse branches on its collar. Their images lie in the original R-by-b
polydisc; `graph_mem_smaller_polydisc` then supplies inclusion in the exact
extension domain when the base lies there. This is a local ingredient of
Prop.5.1, NOT a construction of the global Conditions I--V cover. -/
theorem exists_boundedLinear_extension_and_collar_branches_of_resultant
    (hStein : Ueda.Background.PolydiscSteinExtension)
    (c : ℂ → ℕ → ℂ) (κ : ℕ) (hκ : 0 < κ)
    (R b : ℝ) (hR : 0 < R) (hb : 0 < b)
    (hc : ∀ i < κ + 1, AnalyticOnNhd ℂ (fun x => c x i) (ball 0 R))
    (htop : ∀ x ∈ ball (0 : ℂ) R, c x κ = 1)
    (hc0 : ∀ i < κ, c 0 i = 0)
    (hresultant : ¬ (∀ᶠ x in 𝓝 (0 : ℂ), coefficientResultant c κ x = 0))
    (s e : ℂ × ℂ → ℂ)
    (hS : AnalyticOnNhd ℂ s (planePolydisc R b))
    (hE : AnalyticOnNhd ℂ e (planePolydisc R b))
    (he0 : ∀ z ∈ planePolydisc R b, e z ≠ 0)
    (hs : ∀ z ∈ planePolydisc R b,
      s z = e z * (coefficientPolynomial c (κ + 1) z.1).eval z.2) :
    ∃ aPlus : ℝ, 0 < aPlus ∧ aPlus < R ∧
      ∀ a : ℝ, 0 < a → a < aPlus →
        ∃ D : ℝ, 0 < D ∧
          ∃ E : ↥(boundedHolomorphicSections
            {z | z ∈ planePolydisc a b ∧ s z = 0}) →L[ℂ]
              ↥(boundedHolomorphicSections (planePolydisc a b)),
            ‖E‖ ≤ D ∧
            (∀ f, ∀ z : ↥{z | z ∈ planePolydisc a b ∧ s z = 0},
              (E f).val ⟨z.val, z.property.1⟩ = f.val z) ∧
            ∀ inner : ℝ, 0 < inner → inner < a →
              ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ closedRootCollar s inner aPlus (b / 2),
                ∃ B : TransverseInverseBranch s (planePolydisc R b) p,
                  B.transverseRadius = ε := by
  obtain ⟨aPlus, haPlus, haR, hdegree, hsep, hroots, hbranches⟩ :=
    exists_prepared_radius_and_uniform_collar_branches c κ hκ R b (b / 2)
      hR (half_pos hb) (half_lt_self hb) hc htop hc0 hresultant s e hS hE he0 hs
  refine ⟨aPlus, haPlus, haR, ?_⟩
  intro a ha haa
  have hoperator := exists_boundedHolomorphicExtensionOperator hStein c κ hκ
    a aPlus (b / 2) b ha haa (half_pos hb).le (half_lt_self hb)
    (fun i hi => (hc i hi).mono (ball_subset_ball haR.le))
    (fun x hx hx0 => hsep x (ball_subset_closedBall hx) hx0)
    (fun x hx => hdegree x (ball_subset_closedBall hx))
    (fun x hx y hy => (hroots x (ball_subset_closedBall hx) y hy).le)
  have hsub : planePolydisc a b ⊆ planePolydisc R b := by
    intro z hz
    exact ⟨ball_subset_ball (haa.trans haR).le hz.1, hz.2⟩
  have hsets := planeCurveSet_eq_unit_factor_zeroSet
    (coefficientPolynomial c (κ + 1)) s e a b
    (fun z hz => he0 z (hsub hz)) (fun z hz => hs z (hsub hz))
  -- Keep the inclusion proof in the proposition being transported: the
  -- original z.property.1 is not well-typed for an arbitrary replacement S.
  let ExtensionOn : Set (ℂ × ℂ) → Prop := fun S =>
    ∀ hSV : S ⊆ planePolydisc a b,
      ∃ D : ℝ, 0 < D ∧
        ∃ E : ↥(boundedHolomorphicSections S) →L[ℂ]
            ↥(boundedHolomorphicSections (planePolydisc a b)),
          ‖E‖ ≤ D ∧
          ∀ f, ∀ z : ↥S,
            (E f).val ⟨z.val, hSV z.property⟩ = f.val z
  have hsource : ExtensionOn (planeCurveSet (coefficientPolynomial c (κ + 1)) a b) := by
    intro hSV
    exact hoperator
  have htarget : ExtensionOn {z | z ∈ planePolydisc a b ∧ s z = 0} :=
    Eq.mp (congrArg ExtensionOn hsets) hsource
  obtain ⟨D, hD, E, hbound, hright⟩ := htarget (fun z hz => hz.1)
  exact ⟨D, hD, E, hbound, hright,
    fun inner hi hia => hbranches inner hi (hia.trans haa)⟩

end
end Ueda.Extension
