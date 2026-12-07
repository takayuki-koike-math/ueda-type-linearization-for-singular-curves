module
public import UedaTypeLinearization.Oka.PlaneRelationRepresentatives

/-! Uniform finite generation for kernels of arbitrary finite analytic
matrices on the complex plane of dimension two. Induction on the number of equations reduces this
to the one-row theorem, without assuming a sheaf three-lemma or coherence. -/
@[expose] public section
open Set Filter
open scoped Topology BigOperators
namespace Ueda.Oka
noncomputable section
open Extension
set_option backward.isDefEq.respectTransparency false

structure PlaneMatrixGenerators {m n : ℕ} (A : Fin m → Fin n → (ℂ × ℂ) → ℂ) (p : ℂ × ℂ) where
  domain : Set (ℂ × ℂ)
  isOpen : IsOpen domain
  point_mem : p ∈ domain
  analytic : ∀ r i, AnalyticOnNhd ℂ (A r i) domain
  count : ℕ
  generator : Fin n → Fin count → (ℂ × ℂ) → ℂ
  generator_analytic : ∀ i l, AnalyticOnNhd ℂ (generator i l) domain
  relation : ∀ r l x, x ∈ domain → (∑ i, A r i x * generator i l x) = 0
  generates : ∀ q (hq : q ∈ domain) (g : Fin n → AnalyticPlaneGerm),
    (∀ r, (∑ i, planeGermAt (A r i) q (analytic r i q hq) * g i) = 0) →
    ∃ c : Fin count → AnalyticPlaneGerm,
      ∀ i, g i = ∑ l, planeGermAt (generator i l) q (generator_analytic i l q hq) * c l

theorem exists_planeMatrixGenerators (m n : ℕ)
    (A : Fin m → Fin n → (ℂ × ℂ) → ℂ) (p : ℂ × ℂ) (hA : ∀ r i, AnalyticAt ℂ (A r i) p) :
    Nonempty (PlaneMatrixGenerators A p) := by
  classical
  induction m generalizing n with
  | zero =>
    let G (i l : Fin n) (_ : ℂ × ℂ) : ℂ := if i = l then 1 else 0
    have hG (i l : Fin n) : AnalyticOnNhd ℂ (G i l) univ := fun _ _ => analyticAt_const
    refine ⟨{ domain := univ, isOpen := isOpen_univ, point_mem := mem_univ _,
              analytic := fun r => Fin.elim0 r, count := n, generator := G,
              generator_analytic := hG, relation := fun r => Fin.elim0 r, generates := ?_ }⟩
    intro q hq g _
    refine ⟨g, ?_⟩
    intro i
    have he (l : Fin n) : planeGermAt (G i l) q (hG i l q hq) =
        if i = l then 1 else 0 := by dsimp [G]; split_ifs <;> rfl
    simp only [he]
    simp
  | succ m ih =>
    obtain ⟨D⟩ := exists_planeRelationGenerators (A 0) p (hA 0)
    let B (r : Fin m) (j : Fin D.count) (z : ℂ × ℂ) := ∑ i, A r.succ i z * D.generator j i z
    have hB (r : Fin m) (j : Fin D.count) : AnalyticAt ℂ (B r j) p := by
      convert Finset.analyticAt_sum Finset.univ
        (fun i _ => (hA r.succ i).mul (D.generator_analytic j i p D.point_mem)) using 1
      funext z
      simp only [B, Finset.sum_apply, Pi.mul_apply]
    obtain ⟨E⟩ := ih D.count B hB
    have hAe : ∀ᶠ z in 𝓝 p, ∀ r i, AnalyticAt ℂ (A r i) z :=
      Filter.eventually_all.mpr (fun r => Filter.eventually_all.mpr
        (fun i => (hA r i).eventually_analyticAt))
    obtain ⟨T, hTsub, hT, h0T⟩ := mem_nhds_iff.mp hAe
    let U := T ∩ (D.domain ∩ E.domain)
    have hU : IsOpen U := hT.inter (D.isOpen.inter E.isOpen)
    have h0U : p ∈ U := ⟨h0T, D.point_mem, E.point_mem⟩
    have hAU (r : Fin (m + 1)) (i : Fin n) : AnalyticOnNhd ℂ (A r i) U :=
      fun z hz => hTsub hz.1 r i
    let G (i : Fin n) (l : Fin E.count) (z : ℂ × ℂ) :=
      ∑ j, D.generator j i z * E.generator j l z
    have hG (i : Fin n) (l : Fin E.count) : AnalyticOnNhd ℂ (G i l) U := by
      intro z hz
      convert Finset.analyticAt_sum Finset.univ
        (fun j _ => (D.generator_analytic j i z hz.2.1).mul (E.generator_analytic j l z hz.2.2)) using 1
      funext w
      simp only [G, Finset.sum_apply, Pi.mul_apply]
    refine ⟨{ domain := U, isOpen := hU, point_mem := h0U, analytic := hAU,
              count := E.count, generator := G, generator_analytic := hG,
              relation := ?_, generates := ?_ }⟩
    · intro r l z hz
      change (∑ i, A r i z * ∑ j, D.generator j i z * E.generator j l z) = 0
      rw [contract_sum]
      refine Fin.cases ?_ (fun s => ?_) r
      · simp only [D.relation _ z hz.2.1, zero_mul, Finset.sum_const_zero]
      · exact E.relation s l z hz.2.2
    · intro q hq g hg
      let Aq (r : Fin (m + 1)) (i : Fin n) := planeGermAt (A r i) q (hAU r i q hq)
      let Dq (j : Fin D.count) (i : Fin n) :=
        planeGermAt (D.generator j i) q (D.generator_analytic j i q hq.2.1)
      let Eq (j : Fin D.count) (l : Fin E.count) :=
        planeGermAt (E.generator j l) q (E.generator_analytic j l q hq.2.2)
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun AnalyticPlaneGerm).mp
        (D.generates q hq.2.1 g (hg 0))
      have hc' (i : Fin n) : g i = ∑ j, Dq j i * c j := by
        have he := (congrFun hc i).symm
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using he
      have hBq (r : Fin m) (j : Fin D.count) :
          planeGermAt (B r j) q (E.analytic r j q hq.2.2) = ∑ i, Aq r.succ i * Dq j i := by
        rw [planeGermAt_sum (fun i z => A r.succ i z * D.generator j i z) q
          (fun i => (hAU r.succ i q hq).mul (D.generator_analytic j i q hq.2.1)) (E.analytic r j q hq.2.2)]
        rfl
      have hcb (r : Fin m) :
          (∑ j, planeGermAt (B r j) q (E.analytic r j q hq.2.2) * c j) = 0 := by
        simp only [hBq]
        rw [← contract_sum]
        simpa only [← hc'] using hg r.succ
      obtain ⟨b, hb⟩ := E.generates q hq.2.2 c hcb
      refine ⟨b, ?_⟩
      intro i
      have hGq (l : Fin E.count) : planeGermAt (G i l) q (hG i l q hq) =
          ∑ j, Dq j i * Eq j l := by
        rw [planeGermAt_sum (fun j z => D.generator j i z * E.generator j l z) q
          (fun j => (D.generator_analytic j i q hq.2.1).mul (E.generator_analytic j l q hq.2.2)) (hG i l q hq)]
        rfl
      rw [hc']
      simp only [hGq, hb]
      exact contract_sum (fun j => Dq j i) (fun l j => Eq j l) b

end
end Ueda.Oka
