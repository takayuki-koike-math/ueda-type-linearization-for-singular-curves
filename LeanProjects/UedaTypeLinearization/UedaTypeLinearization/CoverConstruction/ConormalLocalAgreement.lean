module

public import UedaTypeLinearization.CoverConstruction.PrescribedFrameRepresentatives

/-!
# From a conormal equality of germs to equality on a neighbourhood

For actual holomorphic representatives and a local principal defining
ideal, membership in an ideal power is realized by a holomorphic factor
on an open neighbourhood. Thus equality of conormal germs propagates to
nearby centre points. A family of unrelated point frames is not assumed
to be a holomorphic section.
-/

@[expose] public section
open Set Filter
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section

variable {E X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

/-- Vanishing on the centre throughout an open set gives membership in
the actual centre stalk ideal, not just zero point evaluation. -/
theorem scalarPointGerm_mem_center_of_vanishing
    (Z V : Set X) (hV : IsOpen V) (g : X → ℂ)
    (hg : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ g V)
    (hzero : ∀ q ∈ Z ∩ V, g q = 0) (p : X) (hp : p ∈ Z ∩ V) :
    Main.scalarPointGerm V hV g hg p hp.2 ∈ centerStalkIdeal 𝓘(ℂ, E) Z p := by
  apply (mem_centerStalkIdeal_representative 𝓘(ℂ, E) Z p _ g rfl).mpr
  filter_upwards [nhdsWithin_le_nhds (hV.mem_nhds hp.2), self_mem_nhdsWithin] with q hqV hqZ
  exact hzero q ⟨hqZ, hqV⟩

/-- An actual ideal-power germ has an actual local holomorphic factor.
The open set and the factor are outputs; no divisibility background is added. -/
theorem exists_local_factor_of_center_power
    (Z V : Set X) (hV : IsOpen V) (g f : X → ℂ)
    (hg : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ g V)
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f V) (p : X) (hp : p ∈ V)
    (hgen : Ideal.span {Main.scalarPointGerm V hV g hg p hp} =
      centerStalkIdeal 𝓘(ℂ, E) Z p) (n : ℕ)
    (hmem : Main.scalarPointGerm V hV f hf p hp ∈ centerStalkIdeal 𝓘(ℂ, E) Z p ^ n) :
    ∃ (W : Set X) (a : X → ℂ), IsOpen W ∧ p ∈ W ∧ W ⊆ V ∧
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ a W ∧ EqOn f (fun x => g x ^ n * a x) W := by
  rw [← hgen, Ideal.span_singleton_pow] at hmem
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hmem
  obtain ⟨a, ha, hahol⟩ := b.property
  have hhol : ∀ᶠ x in 𝓝 p, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ a x := by
    simpa only [nhdsSet_singleton] using hahol
  have heq : ∀ᶠ x in 𝓝 p, f x = g x ^ n * a x := by
    have hv := congrArg Subtype.val hb
    change (f : Germ (𝓝ˢ ({p} : Set X)) ℂ) =
      (g : Germ (𝓝ˢ ({p} : Set X)) ℂ) ^ n * b.val at hv
    rw [← ha] at hv
    change (f : Germ (𝓝ˢ ({p} : Set X)) ℂ) =
      ((fun x => g x ^ n * a x) : Germ (𝓝ˢ ({p} : Set X)) ℂ) at hv
    simpa only [nhdsSet_singleton, Filter.EventuallyEq] using Germ.coe_eq.mp hv
  have hN : ∀ᶠ x in 𝓝 p, x ∈ V ∧ ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ a x ∧
      f x = g x ^ n * a x := by
    filter_upwards [hV.mem_nhds hp, hhol, heq] with x hx hh he
    exact ⟨hx, hh, he⟩
  obtain ⟨W, hWsub, hW, hpW⟩ := mem_nhds_iff.mp hN
  exact ⟨W, a, hW, hpW, fun _ hx => (hWsub hx).1,
    fun _ hx => (hWsub hx).2.1.contMDiffWithinAt, fun _ hx => (hWsub hx).2.2⟩

/-- A principal ideal-power condition at one point spreads on an actual
open neighbourhood. Only vanishing of the original generator is needed
at neighbouring centre points. -/
theorem center_power_holds_on_neighborhood
    (Z V : Set X) (hV : IsOpen V) (g f : X → ℂ)
    (hg : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ g V)
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f V)
    (hzero : ∀ q ∈ Z ∩ V, g q = 0) (p : X) (hp : p ∈ V)
    (hgen : Ideal.span {Main.scalarPointGerm V hV g hg p hp} =
      centerStalkIdeal 𝓘(ℂ, E) Z p) (n : ℕ)
    (hmem : Main.scalarPointGerm V hV f hf p hp ∈ centerStalkIdeal 𝓘(ℂ, E) Z p ^ n) :
    ∃ W : Set X, IsOpen W ∧ p ∈ W ∧ ∃ hWV : W ⊆ V,
      ∀ q (hq : q ∈ Z ∩ W), Main.scalarPointGerm V hV f hf q (hWV hq.2) ∈
        centerStalkIdeal 𝓘(ℂ, E) Z q ^ n := by
  obtain ⟨W, a, hW, hpW, hWV, ha, heq⟩ :=
    exists_local_factor_of_center_power Z V hV g f hg hf p hp hgen n hmem
  refine ⟨W, hW, hpW, hWV, ?_⟩
  intro q hq
  let I := centerStalkIdeal 𝓘(ℂ, E) Z q
  let gq := Main.scalarPointGerm V hV g hg q (hWV hq.2)
  have hgq : gq ∈ I := scalarPointGerm_mem_center_of_vanishing Z V hV g hg hzero q
    ⟨hq.1, hWV hq.2⟩
  have hspan : Ideal.span ({gq} : Set (HolomorphicAlong 𝓘(ℂ, E) {q})) ≤ I :=
    Ideal.span_le.mpr (singleton_subset_iff.mpr hgq)
  have hgpow : gq ^ n ∈ I ^ n := by
    apply Ideal.pow_right_mono hspan n
    rw [Ideal.span_singleton_pow]
    exact Ideal.subset_span (mem_singleton _)
  have he : Main.scalarPointGerm V hV f hf q (hWV hq.2) =
      gq ^ n * Main.scalarPointGerm W hW a ha q hq.2 := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    change ∀ᶠ x in 𝓝ˢ ({q} : Set X), f x = g x ^ n * a x
    rw [nhdsSet_singleton]
    filter_upwards [hW.mem_nhds hq.2] with x hx
    exact heq hx
  rw [he]
  exact (I ^ n).mul_mem_right _ hgpow

/-- The actual conormal class of a holomorphic function vanishing on C. -/
def conormalClassOfFunction (Z V : Set X) (hV : IsOpen V) (f : X → ℂ)
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f V)
    (hzero : ∀ q ∈ Z ∩ V, f q = 0) (p : X) (hp : p ∈ Z ∩ V) :
    (centerStalkIdeal 𝓘(ℂ, E) Z p).Cotangent :=
  (centerStalkIdeal 𝓘(ℂ, E) Z p).toCotangent
    ⟨Main.scalarPointGerm V hV f hf p hp.2,
      scalarPointGerm_mem_center_of_vanishing Z V hV f hf hzero p hp⟩

/-- Equality of two represented conormal germs is open along C.
This is the local equality step needed when gluing their representatives. -/
theorem conormalClass_eq_on_neighborhood
    (Z V : Set X) (hV : IsOpen V) (g s t : X → ℂ)
    (hg : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ g V)
    (hs : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ s V)
    (ht : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ t V)
    (hg0 : ∀ q ∈ Z ∩ V, g q = 0)
    (hs0 : ∀ q ∈ Z ∩ V, s q = 0) (ht0 : ∀ q ∈ Z ∩ V, t q = 0)
    (p : X) (hp : p ∈ Z ∩ V)
    (hgen : Ideal.span {Main.scalarPointGerm V hV g hg p hp.2} =
      centerStalkIdeal 𝓘(ℂ, E) Z p)
    (heq : conormalClassOfFunction Z V hV s hs hs0 p hp =
      conormalClassOfFunction Z V hV t ht ht0 p hp) :
    ∃ W : Set X, IsOpen W ∧ p ∈ W ∧ ∃ hWV : W ⊆ V,
      ∀ q (hq : q ∈ Z ∩ W),
        conormalClassOfFunction Z V hV s hs hs0 q ⟨hq.1, hWV hq.2⟩ =
        conormalClassOfFunction Z V hV t ht ht0 q ⟨hq.1, hWV hq.2⟩ := by
  have hd : Main.scalarPointGerm V hV (s - t) (hs.sub ht) p hp.2 ∈
      centerStalkIdeal 𝓘(ℂ, E) Z p ^ 2 :=
    (centerStalkIdeal 𝓘(ℂ, E) Z p).toCotangent_eq.mp heq
  obtain ⟨W, hW, hpW, hWV, hlocal⟩ := center_power_holds_on_neighborhood
    Z V hV g (s - t) hg (hs.sub ht) hg0 p hp.2 hgen 2 hd
  refine ⟨W, hW, hpW, hWV, ?_⟩
  intro q hq
  apply (centerStalkIdeal 𝓘(ℂ, E) Z q).toCotangent_eq.mpr
  exact hlocal q hq

/-- Freeze a locally constant coefficient only near the chosen point,
then propagate first-order agreement with its original point-dependent value. -/
theorem locallyConstant_firstOrder_on_neighborhood [T2Space X]
    (Z V : Set X) (hV : IsOpen V) (g s t c : X → ℂ)
    (hg : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ g V)
    (hs : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ s V)
    (ht : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ t V)
    (hc : IsLocallyConstant (fun q : V => c q))
    (hg0 : ∀ q ∈ Z ∩ V, g q = 0) (p : X) (hp : p ∈ V)
    (hgen : Ideal.span {Main.scalarPointGerm V hV g hg p hp} =
      centerStalkIdeal 𝓘(ℂ, E) Z p)
    (hfirst : Main.scalarPointGerm V hV s hs p hp -
      holomorphicConstant 𝓘(ℂ, E) ({p} : Set X) (c p) *
        Main.scalarPointGerm V hV t ht p hp ∈ centerStalkIdeal 𝓘(ℂ, E) Z p ^ 2) :
    ∃ W : Set X, IsOpen W ∧ p ∈ W ∧ ∃ hWV : W ⊆ V,
      ∀ q (hq : q ∈ Z ∩ W),
        Main.scalarPointGerm V hV s hs q (hWV hq.2) -
          holomorphicConstant 𝓘(ℂ, E) ({q} : Set X) (c q) *
            Main.scalarPointGerm V hV t ht q (hWV hq.2) ∈ centerStalkIdeal 𝓘(ℂ, E) Z q ^ 2 := by
  let f := fun x => s x - c p * t x
  have hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f V := hs.sub (contMDiffOn_const.mul ht)
  have hd : Main.scalarPointGerm V hV f hf p hp ∈ centerStalkIdeal 𝓘(ℂ, E) Z p ^ 2 := hfirst
  obtain ⟨W, hW, hpW, hWV, hlocal⟩ :=
    center_power_holds_on_neighborhood Z V hV g f hg hf hg0 p hp hgen 2 hd
  obtain ⟨B, hBsub, hB, hpB⟩ := mem_nhds_iff.mp
    (locallyConstant_on_open_eventually_eq V hV c hc p hp)
  refine ⟨W ∩ B, hW.inter hB, ⟨hpW, hpB⟩, inter_subset_left.trans hWV, ?_⟩
  intro q hq
  rw [hBsub hq.2.2]
  exact hlocal q ⟨hq.1, hq.2.1⟩

end
end Ueda
