module
public import UedaTypeLinearization.Oka.PlanePolynomialGerms

/-! The two-dimensional relation theorem for a prepared finite tuple.
One common finite family generates analytic relations at every point of
an open cylinder. The monic member has the maximal degree bound. -/
@[expose] public section
open Set Filter Polynomial
open scoped Topology BigOperators Classical
namespace Ueda.Oka
noncomputable section
open Extension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

structure PlaneRelationGenerators {ι : Type} [Fintype ι] (f : ι → ℂ × ℂ → ℂ) (p : ℂ × ℂ) where
  domain : Set (ℂ × ℂ)
  isOpen : IsOpen domain
  point_mem : p ∈ domain
  analytic : ∀ i, AnalyticOnNhd ℂ (f i) domain
  count : ℕ
  generator : Fin count → ι → ℂ × ℂ → ℂ
  generator_analytic : ∀ l i, AnalyticOnNhd ℂ (generator l i) domain
  relation : ∀ l z, z ∈ domain → (∑ i, f i z * generator l i z) = 0
  generates : ∀ q (hq : q ∈ domain) (g : ι → AnalyticPlaneGerm),
    (∑ i, planeGermAt (f i) q (analytic i q hq) * g i) = 0 →
    g ∈ Submodule.span AnalyticPlaneGerm
      (range (fun l i => planeGermAt (generator l i) q (generator_analytic l i q hq)))

theorem exists_preparedPlaneRelationGenerators {ι : Type} [Fintype ι]
    (N : ℕ) (c : ι → Fin (N + 1) → ℂ → ℂ) (hc : ∀ i k, AnalyticAt ℂ (c i k) 0)
    (k : ι) (hmonic : ∀ᶠ x in 𝓝 (0 : ℂ), c k (Fin.last N) x = 1) :
    Nonempty (PlaneRelationGenerators (fun i => polynomialFamily (c i)) 0) := by
  obtain ⟨D⟩ := exists_uniformPolynomialRelationGenerators N c hc
  obtain ⟨T, hTsub, hT, h0T⟩ := mem_nhds_iff.mp hmonic
  let U := (D.domain ∩ T) ×ˢ (univ : Set ℂ)
  have hU : IsOpen U := (D.isOpen.inter hT).prod isOpen_univ
  have h0U : (0 : ℂ × ℂ) ∈ U := ⟨⟨D.point_mem, h0T⟩, mem_univ _⟩
  have hfU (i : ι) : AnalyticOnNhd ℂ (polynomialFamily (c i)) U :=
    fun z hz => polynomialFamily_analytic _ _ (fun j => D.analytic i j z.1 hz.1.1)
  let G (l : Fin D.count) (i : ι) := polynomialFamily (fun j => D.coefficient l (i, j))
  have hGU (l : Fin D.count) (i : ι) : AnalyticOnNhd ℂ (G l i) U :=
    fun z hz => polynomialFamily_analytic _ _ (fun j => D.coefficient_analytic l (i, j) z.1 hz.1.1)
  refine ⟨{ domain := U, isOpen := hU, point_mem := h0U, analytic := hfU,
            count := D.count, generator := G, generator_analytic := hGU,
            relation := ?_, generates := ?_ }⟩
  · intro l z hz
    have he := congrArg (Polynomial.eval z.2) (D.relation l z.1 hz.1.1)
    simpa only [G, polynomialFamily, eval_finsetSum, eval_mul, eval_zero] using he
  · intro q hq g hg
    let P (i : ι) := ofFn (N + 1)
      (fun j => coefficientGermAt (c i j) q.1 (D.analytic i j q.1 hq.1.1))
    have hPN (i : ι) : (P i).natDegree ≤ N :=
      Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _)
    have htop : (P k).coeff N = 1 := by
      rw [ofFn_coeff_eq_val_of_lt _ (Nat.lt_succ_self N)]
      apply Subtype.ext
      apply Germ.coe_eq.mpr
      have htend : Tendsto (fun z : ℂ => z + q.1) (𝓝 0) (𝓝 q.1) := by
        simpa only [id_eq, zero_add] using (continuousAt_id.add_const q.1).tendsto (x := (0 : ℂ))
      filter_upwards [htend.eventually (hT.mem_nhds hq.1.2)] with z hz
      exact hTsub hz
    have hPk : (P k).Monic := monic_of_natDegree_le_of_coeff_eq_one N (hPN k) htop
    have hPkN : (P k).natDegree = N :=
      natDegree_eq_of_le_of_coeff_ne_zero (hPN k) (by rw [htop]; exact one_ne_zero)
    have hgP : (∑ i, polynomialAt (constantCoefficient q.2) (P i) * g i) = 0 := by
      have he (i : ι) : planeGermAt (polynomialFamily (c i)) q (hfU i q hq) =
          polynomialAt (constantCoefficient q.2) (P i) :=
        planeGermAt_polynomialFamily (c i) q (fun j => D.analytic i j q.1 hq.1.1)
      simpa only [he] using hg
    have hspan := relation_mem_span_bounded_polynomial_relations_at P N k
      (constantCoefficient q.2) hPN hPk hPkN g hgP
    let K := Submodule.span AnalyticPlaneGerm
      (range (fun l i => planeGermAt (G l i) q (hGU l i q hq)))
    apply (Submodule.span_le.mpr (show polynomialRelationsAt P N (constantCoefficient q.2) ⊆ K from ?_)) hspan
    rintro v ⟨r, hr, hrel, hv⟩
    obtain ⟨d, hd⟩ := D.generates q.1 hq.1.1 r hr hrel
    have he : v = ∑ l, polynomialAt (constantCoefficient q.2) (C (d l)) •
        (fun i => planeGermAt (G l i) q (hGU l i q hq)) := by
      rw [hv]
      funext i
      rw [hd i, map_sum]
      simp only [map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro l _
      rw [show planeGermAt (G l i) q (hGU l i q hq) = _ from
        planeGermAt_polynomialFamily (fun j => D.coefficient l (i, j)) q
          (fun j => D.coefficient_analytic l (i, j) q.1 hq.1.1)]
    rw [he]
    exact K.sum_mem (fun l _ => K.smul_mem _ (Submodule.subset_span (mem_range_self l)))

end
end Ueda.Oka
