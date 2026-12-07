module
public import UedaTypeLinearization.Normalization.PrimeBranch

/-! A transverse vanishing germ is irreducible; proved factoriality makes
its principal ideal prime. This identifies regular curve points algebraically. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace Topology
open scoped Topology Manifold ContDiff
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

theorem transverse_germ_irreducible (V : Set X) (hV : IsOpen V) (f : X → ℂ)
    (hf : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ f V) (p : X) (hp : p ∈ V) (hf0 : f p = 0)
    (e : OpenPartialHomeomorph X (ℂ × ℂ)) (hpe : p ∈ e.source)
    (hei : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ e.symm e.target)
    (hd : deriv (fun t => f (e.symm ((e p).1,t))) (e p).2 ≠ 0) :
    Irreducible (Main.scalarPointGerm V hV f hf p hp) := by
  let F := Main.scalarPointGerm V hV f hf p hp
  refine ⟨?_, ?_⟩
  · intro hunit
    have hv := (hunit.map (holomorphicValue 𝓘(ℂ, ℂ × ℂ) p (mem_singleton p))).ne_zero
    exact hv hf0
  · intro a b hab
    by_cases ha : IsUnit a
    · exact Or.inl ha
    by_cases hb : IsUnit b
    · exact Or.inr hb
    exfalso
    obtain ⟨g, hg, hghol⟩ := a.property
    obtain ⟨h, hh, hhhol⟩ := b.property
    have hga : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ g p := by
      have hgn : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ g q := by
        simpa only [nhdsSet_singleton] using hghol
      exact hgn.self_of_nhds
    have hha : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ h p := by
      have hhn : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ h q := by
        simpa only [nhdsSet_singleton] using hhhol
      exact hhn.self_of_nhds
    have hg0 : g p = 0 := by
      by_contra hn
      apply ha
      apply isUnit_holomorphicAlong_of_value_ne_zero 𝓘(ℂ, ℂ × ℂ) p a
      rwa [holomorphicValue_representative 𝓘(ℂ, ℂ × ℂ) a g hg p (mem_singleton p)]
    have hh0 : h p = 0 := by
      by_contra hn
      apply hb
      apply isUnit_holomorphicAlong_of_value_ne_zero 𝓘(ℂ, ℂ × ℂ) p b
      rwa [holomorphicValue_representative 𝓘(ℂ, ℂ × ℂ) b h hh p (mem_singleton p)]
    have heq : f =ᶠ[𝓝 p] (fun q => g q * h q) := by
      have hhg := congrArg Subtype.val hab
      change (f : Germ (𝓝ˢ ({p} : Set X)) ℂ) = a.val * b.val at hhg
      rw [← hg, ← hh] at hhg
      simpa only [nhdsSet_singleton] using (Germ.coe_eq.mp hhg)
    have heiAt := hei.contMDiffAt (e.open_target.mem_nhds (e.map_source hpe))
    have hgAt : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ (g ∘ e.symm) (e p) := by
      apply ContMDiffAt.comp (e p) _ heiAt
      rwa [e.left_inv hpe]
    have hhAt : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ (h ∘ e.symm) (e p) := by
      apply ContMDiffAt.comp (e p) _ heiAt
      rwa [e.left_inv hpe]
    have hline : DifferentiableAt ℂ (fun t : ℂ => ((e p).1,t)) (e p).2 :=
      (differentiableAt_const _).prodMk differentiableAt_id
    have hgd := (hgAt.contDiffAt.differentiableAt (by simp)).comp (e p).2 hline
    have hhd := (hhAt.contDiffAt.differentiableAt (by simp)).comp (e p).2 hline
    have htend : Tendsto (fun t : ℂ => e.symm ((e p).1,t)) (𝓝 (e p).2) (𝓝 p) := by
      have h := ((e.symm.continuousAt (e.map_source hpe)).comp
        (f := fun t : ℂ => ((e p).1,t)) hline.continuousAt).tendsto
      change Tendsto (fun t : ℂ => e.symm ((e p).1,t)) (𝓝 (e p).2) (𝓝 (e.symm (e p))) at h
      rw [e.left_inv hpe] at h
      exact h
    have heq' := heq.comp_tendsto htend
    have hder := ((hgd.hasDerivAt.mul hhd.hasDerivAt).congr_of_eventuallyEq heq').deriv
    apply hd
    simpa only [Function.comp_def, Prod.mk.eta, e.left_inv hpe, hg0, hh0,
      mul_zero, zero_mul, add_zero] using hder

theorem regular_point_prime (C : Set X) (hC : Geometry.ReducedAnalyticCurve C)
    (p : X) (hp : p ∈ C) (hr : Geometry.IsRegularAt C p) :
    (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C p).IsPrime := by
  obtain ⟨e, hpe, he, hei, hzero⟩ := hr
  let f : X → ℂ := fun q => (e q).2
  have hf : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ f e.source :=
    contDiff_snd.contMDiff.comp_contMDiffOn he
  have hf0 : f p = 0 := (hzero p hpe).mp hp
  have hline : ContinuousAt (fun t : ℂ => ((e p).1,t)) (e p).2 :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hsame : (fun t => f (e.symm ((e p).1,t))) =ᶠ[𝓝 (e p).2] id := by
    filter_upwards [hline.preimage_mem_nhds (e.open_target.mem_nhds (e.map_source hpe))] with t ht
    exact congrArg Prod.snd (e.right_inv ht)
  have hd : deriv (fun t => f (e.symm ((e p).1,t))) (e p).2 ≠ 0 := by
    rw [hsame.deriv_eq, (hasDerivAt_id (e p).2).deriv]
    exact one_ne_zero
  have hgen := Oka.generates_of_transverse_derivative C hC e.source e.open_source f hf
    (fun q hq => (hzero q hq.2).mp hq.1) p hp hpe e hpe hei hd
  letI := Background.surfacePoint_uniqueFactorization_unconditional X p
  have hi := transverse_germ_irreducible e.source e.open_source f hf p hpe hf0 e hpe hei hd
  rw [← hgen]
  exact (Ideal.span_singleton_prime hi.prime.ne_zero).mpr hi.prime

end
end Ueda.Normalization
