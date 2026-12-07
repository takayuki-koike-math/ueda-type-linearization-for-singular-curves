module
public import UedaTypeLinearization.Oka.BoundedPolynomialRelations
public import UedaTypeLinearization.Oka.OneVariableGerms

/-! The bounded-degree relation theorem at an arbitrary fibre centre. The
coordinate translation is a genuine polynomial automorphism, so the degree
bound and every relation are preserved. -/
@[expose] public section
open Set Filter Polynomial
open scoped Topology BigOperators
namespace Ueda.Oka
noncomputable section
open Extension Extension.AnalyticPlaneGerm
set_option backward.isDefEq.respectTransparency false

def polynomialAt (b : AnalyticCoefficientGerm) : AnalyticCoefficientGerm[X] →+* AnalyticPlaneGerm :=
  polynomial.comp (algEquivAevalXAddC b).toRingHom

def polynomialRelationsAt {ι : Type} [Fintype ι]
    (P : ι → AnalyticCoefficientGerm[X]) (N : ℕ) (b : AnalyticCoefficientGerm) :
    Set (ι → AnalyticPlaneGerm) :=
  {g | ∃ r : ι → AnalyticCoefficientGerm[X],
    (∀ i, (r i).natDegree ≤ N) ∧ (∑ i, P i * r i) = 0 ∧ g = fun i => polynomialAt b (r i)}

theorem natDegree_translate (b : AnalyticCoefficientGerm) (p : AnalyticCoefficientGerm[X]) :
    ((algEquivAevalXAddC b) p).natDegree = p.natDegree := by
  change (p.comp (X + C b)).natDegree = p.natDegree
  rw [natDegree_comp, natDegree_X_add_C, mul_one]

theorem relation_mem_span_bounded_polynomial_relations_at {ι : Type} [Fintype ι]
    (P : ι → AnalyticCoefficientGerm[X]) (N : ℕ) (k : ι) (b : AnalyticCoefficientGerm)
    (hP : ∀ i, (P i).natDegree ≤ N) (hk : (P k).Monic) (hkN : (P k).natDegree = N)
    (g : ι → AnalyticPlaneGerm) (hg : ∑ i, polynomialAt b (P i) * g i = 0) :
    g ∈ Submodule.span AnalyticPlaneGerm (polynomialRelationsAt P N b) := by
  classical
  let e := algEquivAevalXAddC b
  have hnd (p : AnalyticCoefficientGerm[X]) : (e p).natDegree = p.natDegree :=
    natDegree_translate b p
  have hnds (p : AnalyticCoefficientGerm[X]) : (e.symm p).natDegree = p.natDegree := by
    rw [← hnd (e.symm p), e.apply_symm_apply]
  have hmonic : (e (P k)).Monic := hk.comp_X_add_C b
  have hh := relation_mem_span_bounded_polynomial_relations (fun i => e (P i)) N k
    (fun i => (hnd (P i)) ▸ hP i) hmonic ((hnd (P k)).trans hkN) g hg
  apply (Submodule.span_mono (show polynomialRelations (fun i => e (P i)) N ⊆
      polynomialRelationsAt P N b from ?_)) hh
  rintro v ⟨r, hr, hrel, hv⟩
  refine ⟨fun i => e.symm (r i), fun i => (hnds (r i)) ▸ hr i, ?_, ?_⟩
  · apply e.injective
    rw [map_sum, map_zero]
    simpa only [map_mul, e.apply_symm_apply] using hrel
  · rw [hv]
    funext i
    change polynomial (r i) = polynomial (e (e.symm (r i)))
    rw [e.apply_symm_apply]

end
end Ueda.Oka
