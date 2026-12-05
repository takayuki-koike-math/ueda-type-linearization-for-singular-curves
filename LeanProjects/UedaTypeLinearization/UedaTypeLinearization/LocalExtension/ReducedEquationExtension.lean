module

public import UedaTypeLinearization.LocalExtension.WeierstrassPreparationInput
public import UedaTypeLinearization.LocalExtension.CoordinateExtensionTransport
public import UedaTypeLinearization.LocalExtension.ResultantExtension

/-!
# From a reduced local equation to the same-domain extension and collar

Round11: NEW, UNCOMPILED at delivery.

The classical arguments are BG-001-POLYDISC, BG-002-PREP, BG-002-RED-SIMPLE.
The input is the actual analytic equation s in C² centered at zero, with the
explicit no-repeated-analytic-factor condition. Preparation, a nonzero
resultant germ, the final radii, the bounded linear operator, and the common
width are NOT extra hypotheses of the final theorem.

The forward equation stays s in original coordinates, and s ∘ L in adapted
coordinates. Scalar sup norms are preserved as bounds when the operator is
transported through L. We do not claim the global Conditions I--V cover.
-/

@[expose] public section

open Set Metric Polynomial Filter
open scoped Topology ContDiff Manifold BoundedContinuousFunction

namespace Ueda.Extension

noncomputable section

namespace PlanePreparation

variable {s : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)}

/-- An actual neighborhood in the ORIGINAL coordinates. -/
def originalDomain (Q : PlanePreparation s Ω) (a : ℝ) : Set (ℂ × ℂ) :=
  Q.coordinateChange '' planePolydisc a Q.fiberRadius

/-- The original equation's zero set on that neighborhood. -/
def originalCenter (Q : PlanePreparation s Ω) (a : ℝ) : Set (ℂ × ℂ) :=
  {w | w ∈ Q.originalDomain a ∧ s w = 0}

theorem isOpen_originalDomain (Q : PlanePreparation s Ω) (a : ℝ) :
    IsOpen (Q.originalDomain a) :=
  Q.coordinateChange.toHomeomorph.isOpenMap _ (isOpen_ball.prod isOpen_ball)

theorem zero_mem_originalDomain (Q : PlanePreparation s Ω) {a : ℝ} (ha : 0 < a) :
    (0 : ℂ × ℂ) ∈ Q.originalDomain a := by
  exact ⟨0, ⟨mem_ball_self ha, mem_ball_self Q.fiberRadius_pos⟩, map_zero _⟩

theorem originalDomain_subset (Q : PlanePreparation s Ω) {a : ℝ}
    (ha : a ≤ Q.baseRadius) : Q.originalDomain a ⊆ Ω := by
  rintro w ⟨z, hz, rfl⟩
  exact Q.mapsTo ⟨ball_subset_ball ha hz.1, hz.2⟩

/-- This is equality of actual sets, not an asserted isomorphism of arbitrary
(nonreduced) analytic structure sheaves. -/
theorem originalCenter_eq_image (Q : PlanePreparation s Ω) (a : ℝ) :
    Q.originalCenter a = Q.coordinateChange ''
      {z | z ∈ planePolydisc a Q.fiberRadius ∧ s (Q.coordinateChange z) = 0} :=
  (image_equation_zeroSet_linear Q.coordinateChange s _).symm

/-- An actual inverse branch in adapted coordinates gives a parametrization
in the original prescribed neighborhood, and it still defines s=w. -/
theorem original_inverse_graph (Q : PlanePreparation s Ω)
    {p : ℂ × ℂ}
    (B : TransverseInverseBranch (fun z => s (Q.coordinateChange z))
      (planePolydisc Q.baseRadius Q.fiberRadius) p)
    {z : ℂ × ℂ} (hz : z ∈ B.targetBox) :
    Q.coordinateChange (z.1, B.Y z) ∈ Ω ∧
      s (Q.coordinateChange (z.1, B.Y z)) = z.2 := by
  exact ⟨Q.mapsTo (B.graph_mem_original_domain hz), B.inverse_equation hz⟩

/-- When the base coordinate lies in the smaller disc, the branch is in the
SAME original-coordinate neighborhood used by the extension operator. -/
theorem original_inverse_graph_mem_smaller (Q : PlanePreparation s Ω)
    {p : ℂ × ℂ}
    (B : TransverseInverseBranch (fun z => s (Q.coordinateChange z))
      (planePolydisc Q.baseRadius Q.fiberRadius) p)
    {a : ℝ} {z : ℂ × ℂ} (hz : z ∈ B.targetBox)
    (hza : z.1 ∈ ball (0 : ℂ) a) :
    Q.coordinateChange (z.1, B.Y z) ∈ Q.originalDomain a := by
  have hdom := B.graph_mem_original_domain hz
  exact mem_image_of_mem _ (show (z.1, B.Y z) ∈ planePolydisc a Q.fiberRadius from
    ⟨hza, hdom.2⟩)

/-- Transport an extension already constructed in adapted coordinates to the
original equation. This theorem is proved without new analytic background. -/
theorem transport_extension (Q : PlanePreparation s Ω) (a D : ℝ) (hD : 0 ≤ D)
    (E : ↥(boundedHolomorphicSections
      {z | z ∈ planePolydisc a Q.fiberRadius ∧ s (Q.coordinateChange z) = 0}) →L[ℂ]
      ↥(boundedHolomorphicSections (planePolydisc a Q.fiberRadius)))
    (hE : ‖E‖ ≤ D)
    (hres : ∀ f, ∀ z : ↥{z | z ∈ planePolydisc a Q.fiberRadius ∧
      s (Q.coordinateChange z) = 0}, (E f).val ⟨z.val, z.property.1⟩ = f.val z) :
    ∃ E' : ↥(boundedHolomorphicSections (Q.originalCenter a)) →L[ℂ]
        ↥(boundedHolomorphicSections (Q.originalDomain a)),
      ‖E'‖ ≤ D ∧ ∀ f, ∀ z : ↥(Q.originalCenter a),
        (E' f).val ⟨z.val, z.property.1⟩ = f.val z := by
  apply exists_boundedLinear_extension_of_linear_coordinates Q.coordinateChange
    {z | z ∈ planePolydisc a Q.fiberRadius ∧ s (Q.coordinateChange z) = 0}
    (planePolydisc a Q.fiberRadius) (Q.originalCenter a) (Q.originalDomain a)
    (fun _ hz => hz.1) (fun _ hz => hz.1) ?_ ?_ ?_ D hD E hE hres
  · intro z hz
    exact ⟨mem_image_of_mem _ hz.1, hz.2⟩
  · intro w hw
    rcases hw with ⟨⟨z, hz, rfl⟩, hzero⟩
    simpa only [Set.mem_ofPred_eq, ContinuousLinearEquiv.symm_apply_apply] using And.intro hz hzero
  · rintro w ⟨z, hz, rfl⟩
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz

/-- Supply the former model inputs from the registered generic-fibre statement
and the ACTUAL reduced equation, then call the verified Round10 endpoint. -/
theorem exists_extension_and_collar_in_original_coordinates
    (Q : PlanePreparation s Ω)
    (hStein : Ueda.Background.PolydiscSteinExtension)
    (hSimple : Ueda.Background.ReducedWeierstrassSimpleFibres)
    (hs : AnalyticOnNhd ℂ s Ω) (hred : NoRepeatedAnalyticFactorAt s 0) :
    ∃ aPlus : ℝ, 0 < aPlus ∧ aPlus < Q.baseRadius ∧
      ∀ a : ℝ, 0 < a → a < aPlus →
        ∃ D : ℝ, 0 < D ∧
          ∃ E : ↥(boundedHolomorphicSections (Q.originalCenter a)) →L[ℂ]
              ↥(boundedHolomorphicSections (Q.originalDomain a)),
            ‖E‖ ≤ D ∧
            (∀ f, ∀ z : ↥(Q.originalCenter a),
              (E f).val ⟨z.val, z.property.1⟩ = f.val z) ∧
            ∀ inner : ℝ, 0 < inner → inner < a →
              ∃ ε : ℝ, 0 < ε ∧
                ∀ p ∈ closedRootCollar (fun z => s (Q.coordinateChange z))
                    inner aPlus (Q.fiberRadius / 2),
                  ∃ B : TransverseInverseBranch (fun z => s (Q.coordinateChange z))
                      (planePolydisc Q.baseRadius Q.fiberRadius) p,
                    B.transverseRadius = ε := by
  obtain ⟨aPlus, haPlus, haR, hlocal⟩ :=
    exists_boundedLinear_extension_and_collar_branches_of_resultant hStein
      Q.coefficient Q.degree Q.degree_pos Q.baseRadius Q.fiberRadius
      Q.baseRadius_pos Q.fiberRadius_pos Q.coefficient_analytic Q.leading_one Q.lower_zero
      (Q.resultant_not_zero_germ hSimple hred)
      (fun z => s (Q.coordinateChange z)) Q.unit (Q.equation_analytic hs)
      Q.unit_analytic Q.unit_nonzero Q.factorization
  refine ⟨aPlus, haPlus, haR, ?_⟩
  intro a ha haa
  obtain ⟨D, hD, E, hE, hres, hcollar⟩ := hlocal a ha haa
  obtain ⟨E', hE', hres'⟩ := Q.transport_extension a D hD.le E hE hres
  exact ⟨D, hD, E', hE', hres', hcollar⟩

end PlanePreparation

/-- Local endpoint for a reduced analytic equation centered at zero.
The preparation Q is an OUTPUT. The only accepted background arguments are
hStein, hPrep, hSimple. Supplied hypotheses hred/hs/hs0 concern the original
function, not the existence of estimates, a cover, or a prepared model.

The adapted-coordinate collar maps into originalDomain by the proved
PlanePreparation.original_inverse_graph_mem_smaller; the originalDomain is
open, contains 0, and is subordinate to Ω by the preceding lemmas.
This is not yet a theorem constructing the global Prop.5.1 cover. -/
theorem exists_local_extension_and_collar_of_reduced_equation
    (hStein : Ueda.Background.PolydiscSteinExtension)
    (hPrep : Ueda.Background.PlaneWeierstrassPreparation)
    (hSimple : Ueda.Background.ReducedWeierstrassSimpleFibres)
    (Ω : Set (ℂ × ℂ)) (hΩ : IsOpen Ω) (h0 : (0 : ℂ × ℂ) ∈ Ω)
    (s : ℂ × ℂ → ℂ) (hs : AnalyticOnNhd ℂ s Ω) (hs0 : s 0 = 0)
    (hred : NoRepeatedAnalyticFactorAt s 0) :
    ∃ Q : PlanePreparation s Ω, ∃ aPlus : ℝ,
      0 < aPlus ∧ aPlus < Q.baseRadius ∧
      ∀ a : ℝ, 0 < a → a < aPlus →
        IsOpen (Q.originalDomain a) ∧ (0 : ℂ × ℂ) ∈ Q.originalDomain a ∧
        Q.originalDomain a ⊆ Ω ∧
        ∃ D : ℝ, 0 < D ∧
          ∃ E : ↥(boundedHolomorphicSections (Q.originalCenter a)) →L[ℂ]
              ↥(boundedHolomorphicSections (Q.originalDomain a)),
            ‖E‖ ≤ D ∧
            (∀ f, ∀ z : ↥(Q.originalCenter a),
              (E f).val ⟨z.val, z.property.1⟩ = f.val z) ∧
            ∀ inner : ℝ, 0 < inner → inner < a →
              ∃ ε : ℝ, 0 < ε ∧
                ∀ p ∈ closedRootCollar (fun z => s (Q.coordinateChange z))
                    inner aPlus (Q.fiberRadius / 2),
                  ∃ B : TransverseInverseBranch (fun z => s (Q.coordinateChange z))
                      (planePolydisc Q.baseRadius Q.fiberRadius) p,
                    B.transverseRadius = ε := by
  obtain ⟨Q⟩ := exists_planePreparation_of_reduced hPrep Ω hΩ h0 s hs hs0 hred
  obtain ⟨aPlus, haPlus, haR, hlocal⟩ :=
    Q.exists_extension_and_collar_in_original_coordinates hStein hSimple hs hred
  refine ⟨Q, aPlus, haPlus, haR, ?_⟩
  intro a ha haa
  exact ⟨Q.isOpen_originalDomain a, Q.zero_mem_originalDomain ha,
    Q.originalDomain_subset (haa.trans haR).le, hlocal a ha haa⟩

end
end Ueda.Extension
