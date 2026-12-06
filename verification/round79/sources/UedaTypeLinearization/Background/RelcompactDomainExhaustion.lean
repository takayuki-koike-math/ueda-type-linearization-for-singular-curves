module
public import UedaTypeLinearization.Background.SurfaceMontelCountableStep
public import Mathlib.Topology.Compactness.SigmaCompact

/-! A relatively compact domain is second countable, without imposing
second countability on the whole ambient surface. -/
@[expose] public section
open Set TopologicalSpace Topology
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]

theorem relcompact_surface_domain_secondCountable (V : Set X)
    (hcompact : IsCompact (closure V)) : SecondCountableTopology V := by
  classical
  obtain ⟨t, ht⟩ := hcompact.elim_finite_subcover
    (fun x : X => (chartAt (ℂ × ℂ) x).source)
    (fun x => (chartAt (ℂ × ℂ) x).open_source)
    (by intro x _; exact mem_iUnion.mpr ⟨x, mem_chart_source _ x⟩)
  let W : t → Set V := fun i => Subtype.val ⁻¹' (chartAt (ℂ × ℂ) i.val).source
  have hW (i : t) : IsOpen (W i) :=
    (chartAt (ℂ × ℂ) i.val).open_source.preimage continuous_subtypeVal
  let : ∀ i : t, SecondCountableTopology (W i) := fun i => by
    let : SecondCountableTopology (chartAt (ℂ × ℂ) i.val).source :=
      (chartAt (ℂ × ℂ) i.val).secondCountableTopology_source
    let m : W i → (chartAt (ℂ × ℂ) i.val).source := fun x => ⟨x.val.val, x.property⟩
    have hm : IsEmbedding m := by
      refine ⟨?_, ?_⟩
      · have hh : IsInducing ((Subtype.val : (chartAt (ℂ × ℂ) i.val).source → X) ∘ m) := by
          change IsInducing ((Subtype.val : V → X) ∘ (Subtype.val : W i → V))
          exact IsInducing.subtypeVal.comp IsInducing.subtypeVal
        exact IsInducing.subtypeVal.of_comp_iff.mp hh
      · intro a b hab
        exact Subtype.ext (Subtype.ext
          (congrArg (fun z : (chartAt (ℂ × ℂ) i.val).source => z.val) hab))
    exact hm.secondCountableTopology
  apply secondCountableTopology_of_countable_cover hW
  apply eq_univ_of_forall
  intro x
  obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (ht (subset_closure x.property))
  exact mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩

def relcompact_surface_domain_exhaustion (V : Set X) (hV : IsOpen V)
    (hcompact : IsCompact (closure V)) : CompactExhaustion V := by
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (ℂ × ℂ) X
  let : LocallyCompactSpace V := hV.locallyCompactSpace
  let : SecondCountableTopology V := relcompact_surface_domain_secondCountable V hcompact
  exact CompactExhaustion.choice V

end
end Ueda
