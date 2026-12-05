module

public import UedaTypeLinearization.LocalExtension.TransverseLocalInverse
public import UedaTypeLinearization.LocalExtension.CompactWidths

/-!
# Same-domain inverse branches of common transverse width

Round10: UNCOMPILED. Individual branches are actually constructed with the
inverse theorem. The finite-width theorem from Round5 is then reused, and
branches are recentered without changing their inverse functions. No single
global inverse over an annulus is postulated.

The compact collar is constructed as a closed part of a compact polydisc.
The inverse remains in the original outer domain. Since its first component
is unchanged, fixing a smaller horizontal disc puts its graph in the SAME
smaller polydisc used for extension; this is not an independent inclusion
hypothesis.
-/

@[expose] public section

open Set Metric Polynomial Filter
open scoped Topology ContDiff

namespace Ueda.Extension

noncomputable section

/-- Compactness turns actual local analytic inverses into inverses at every
centre with ONE transverse width. Base discs may depend on the centre. -/
theorem exists_uniform_transverseInverseBranches
    (s : ℂ × ℂ → ℂ) (V : Set (ℂ × ℂ)) (hV : IsOpen V)
    (hs : AnalyticOnNhd ℂ s V) (K : Set (ℂ × ℂ)) (hK : IsCompact K)
    (hKV : K ⊆ V) (hzero : ∀ p ∈ K, s p = 0)
    (hvertical : ∀ p ∈ K, deriv (fun t => s (p.1, t)) p.2 ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ K,
      ∃ B : TransverseInverseBranch s V p, B.transverseRadius = ε := by
  classical
  let branch : (p : K) → TransverseInverseBranch s V p.val := fun p =>
    Classical.choice (exists_transverseInverseBranch s V hV p.val (hKV p.property)
      (hs p.val (hKV p.property)) (hzero p.val p.property) (hvertical p.val p.property))
  have hcover : K ⊆ ⋃ p : K, (branch p).source := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, (branch ⟨p, hp⟩).center_mem_source⟩
  obtain ⟨t, ε, hε, hcov, hwidth⟩ := exists_finite_subcover_with_width
    K hK (fun p : K => (branch p).source)
    (fun p => (branch p).isOpen_source) hcover
    (fun p => (branch p).transverseRadius) (fun p => (branch p).transverse_pos)
  refine ⟨ε, hε, ?_⟩
  intro p hp
  obtain ⟨q, hq⟩ := mem_iUnion.mp (hcov hp)
  obtain ⟨hqt, hpq⟩ := mem_iUnion.mp hq
  exact (branch q).exists_recenter_with_width p hpq (hzero p hp) ε hε (hwidth q hqt).le

/-- The inner boundary is removed but the outer boundary is retained. This
is the actual compact zero set used for the collar, not a new compactness axiom. -/
def closedRootCollar (s : ℂ × ℂ → ℂ) (inner outer vertical : ℝ) : Set (ℂ × ℂ) :=
  s ⁻¹' {(0 : ℂ)} ∩
    ((closedBall (0 : ℂ) outer \ ball (0 : ℂ) inner) ×ˢ closedBall (0 : ℂ) vertical)

/-- Continuity only on the original open domain is needed for the compact
collar, not continuity of the arbitrarily extended ambient function globally. -/
theorem isCompact_closedRootCollar
    (s : ℂ × ℂ → ℂ) (R b inner outer vertical : ℝ)
    (houter : outer < R) (hvertical : vertical < b)
    (hs : ContinuousOn s (planePolydisc R b)) :
    IsCompact (closedRootCollar s inner outer vertical) := by
  let K := (closedBall (0 : ℂ) outer \ ball (0 : ℂ) inner) ×ˢ
    closedBall (0 : ℂ) vertical
  have hK : IsCompact K :=
    ((isCompact_closedBall (0 : ℂ) outer).diff isOpen_ball).prod
      (isCompact_closedBall (0 : ℂ) vertical)
  have hsub : K ⊆ planePolydisc R b := by
    intro z hz
    exact ⟨closedBall_subset_ball houter hz.1.1,
      closedBall_subset_ball hvertical hz.2⟩
  obtain ⟨T, hT, hEq⟩ := continuousOn_iff_isClosed.mp (hs.mono hsub)
    {(0 : ℂ)} isClosed_singleton
  change IsCompact (s ⁻¹' {(0 : ℂ)} ∩ K)
  rw [hEq]
  exact hK.inter_left hT

/-- Restricting the base coordinate alone retains the SAME smaller extension
polydisc. The inverse was constructed in the larger prescribed domain. -/
theorem TransverseInverseBranch.graph_mem_smaller_polydisc
    {s : ℂ × ℂ → ℂ} {R a b : ℝ} {p z : ℂ × ℂ}
    (B : TransverseInverseBranch s (planePolydisc R b) p)
    (hz : z ∈ B.targetBox) (hza : z.1 ∈ ball (0 : ℂ) a) :
    (z.1, B.Y z) ∈ planePolydisc a b := by
  exact ⟨hza, (B.graph_mem_original_domain hz).2⟩

/-- A closed transverse disc of STRICTLY smaller radius stays inside the
original domain, and inside each smaller polydisc when the base does. -/
theorem TransverseInverseBranch.closed_graph_mem_smaller_polydisc
    {s : ℂ × ℂ → ℂ} {R a b η : ℝ} {p z : ℂ × ℂ}
    (B : TransverseInverseBranch s (planePolydisc R b) p)
    (hη : η < B.transverseRadius)
    (hz : z ∈ ball p.1 B.horizontalRadius ×ˢ closedBall (0 : ℂ) η)
    (hza : z.1 ∈ ball (0 : ℂ) a) :
    (z.1, B.Y z) ∈ planePolydisc a b :=
  B.graph_mem_smaller_polydisc ⟨hz.1, closedBall_subset_ball hη hz.2⟩ hza

/-- Same radius for root bounds, punctured regularity, and actual local
inverse branches of uniform width along every compact collar. The only
nonzero-germ input concerns the explicit coefficient resultant; neither the
branches, their uniform width nor their domain inclusion are inputs. -/
theorem exists_prepared_radius_and_uniform_collar_branches
    (c : ℂ → ℕ → ℂ) (κ : ℕ) (hκ : 0 < κ)
    (R b b₀ : ℝ) (hR : 0 < R) (hb₀ : 0 < b₀) (hb₀b : b₀ < b)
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
      (∀ x ∈ closedBall (0 : ℂ) aPlus,
        (coefficientPolynomial c (κ + 1) x).natDegree = κ) ∧
      (∀ x ∈ closedBall (0 : ℂ) aPlus, x ≠ 0 →
        (coefficientPolynomial c (κ + 1) x).Separable) ∧
      (∀ x ∈ closedBall (0 : ℂ) aPlus, ∀ y,
        (coefficientPolynomial c (κ + 1) x).eval y = 0 → ‖y‖ < b₀) ∧
      ∀ inner : ℝ, 0 < inner → inner < aPlus →
        ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ closedRootCollar s inner aPlus b₀,
          ∃ B : TransverseInverseBranch s (planePolydisc R b) p,
            B.transverseRadius = ε := by
  obtain ⟨aPlus, haPlus, haR, hdeg, hsep, hroots, hvertical⟩ :=
    exists_prepared_radius_with_vertical_regularity c κ hκ R b b₀ hR hb₀
      hc htop hc0 hresultant s e hE he0 hs
  refine ⟨aPlus, haPlus, haR, hdeg, hsep, hroots, ?_⟩
  intro inner hi _
  let K := closedRootCollar s inner aPlus b₀
  have hKV : K ⊆ planePolydisc R b := by
    intro p hp
    exact ⟨closedBall_subset_ball haR hp.2.1.1,
      closedBall_subset_ball hb₀b hp.2.2⟩
  have hK := isCompact_closedRootCollar s R b inner aPlus b₀ haR hb₀b hS.continuousOn
  apply exists_uniform_transverseInverseBranches s (planePolydisc R b)
    (isOpen_ball.prod isOpen_ball) hS K hK hKV
  · intro p hp
    exact Set.mem_singleton_iff.mp hp.1
  · intro p hp
    have hp0 : p.1 ≠ 0 := by
      intro heq
      exact hp.2.1.2 (by simpa only [heq] using (mem_ball_self hi : (0 : ℂ) ∈ ball 0 inner))
    exact hvertical p.1 hp.2.1.1 hp0 p.2 (hKV hp).2 (Set.mem_singleton_iff.mp hp.1)

end
end Ueda.Extension
