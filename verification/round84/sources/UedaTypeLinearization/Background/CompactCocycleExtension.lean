module
public import UedaTypeLinearization.Background.FlatNeighborhoodExtension

/-! Locally constant unitary cocycles on compact subsets of Hausdorff
spaces extend after shrinking a finite open cover. The proof uses the
previously proved compact-fiber extension and finite pair/triple shrinking.
No manifold, analytic-curve, triangulation, or sheaf-continuity premise is used.
All transition values on the remaining center overlaps are retained exactly. -/
@[expose] public section
open Set Filter
open scoped Topology
namespace Ueda.Flat
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {X J : Type} [TopologicalSpace X] [T2Space X] [Fintype J]

/-- A finite cover can be shrunk so that an actual center cocycle extends
to its ambient overlaps, with the same index set and exact agreement. -/
theorem finite_neighborhoodCocycleExtension
    (C : Set X) (hC : IsCompact C) (U : J → Set X)
    (hU : ∀ j, IsOpen (U j)) (hcover : C ⊆ ⋃ j, U j)
    (t : Cocycle (fun j => (Subtype.val : C → X) ⁻¹' U j)) :
    ∃ H : NeighborhoodCocycleExtension C U t J, H.source = id := by
  classical
  let V : J → Set C := fun j => (Subtype.val : C → X) ⁻¹' U j
  let T (j k : J) : ↥(C ∩ (U j ∩ U k)) → Circle :=
    fun p => t.val j k ⟨⟨p.val, p.property.1⟩, p.property.2⟩
  have hT (j k : J) : IsLocallyConstant (T j k) :=
    (t.val j k).isLocallyConstant.comp_continuous
      ((continuous_subtypeVal.subtype_mk _).subtype_mk _)
  obtain ⟨L, hL, hLU, hCL⟩ := hC.finite_compact_cover Finset.univ U
    (fun j _ => hU j) (by simpa only [Finset.mem_univ, iUnion_true] using hcover)
  have hcoverL : C ⊆ ⋃ j, L j := by
    rw [hCL]
    simp only [Finset.mem_univ, iUnion_true, subset_refl]
  have hLC (j : J) : L j ⊆ C := by
    rw [hCL]
    exact subset_iUnion_of_subset j (subset_iUnion_of_subset (Finset.mem_univ j) subset_rfl)
  have hex (j k : J) : ∃ (N : Set X) (g : X → Circle),
      IsOpen N ∧ L j ∩ L k ⊆ N ∧
      IsLocallyConstant (fun x : N => g x) ∧
      (∀ (x : X) (hx : x ∈ C ∩ (U j ∩ U k)), x ∈ N → g x = T j k ⟨x, hx⟩) ∧
      ∀ x ∈ N, True := by
    apply Ueda.locallyConstant_extension_near_compact
      (C ∩ (U j ∩ U k)) (L j ∩ L k) ((hL j).inter (hL k))
      (fun x hx => ⟨hLC j hx.1, hLU j hx.1, hLU k hx.2⟩) (T j k) (hT j k)
      (fun _ _ => True)
    intro p
    exact Filter.Eventually.of_forall (fun _ => trivial)
  choose N g hNo hLN hloc hmatch _ using hex
  obtain ⟨W, hWo, _, hWU, hWN, hcoverW⟩ :=
    SiegelMajorant.Theorem38.finite_compact_cover_shrink C L U N
      hcoverL hL hU hLU hNo hLN
  have hlocW (j k : J) : IsLocallyConstant (fun x : ↥(W j ∩ W k) => g j k x) :=
    (hloc j k).comp_continuous
      (continuous_subtypeVal.subtype_mk (fun x => hWN j k x.property))
  have hmatchW (j k : J) (x : C) (hj : (x : X) ∈ W j) (hk : (x : X) ∈ W k) :
      g j k x = t.val j k ⟨x, hWU j hj, hWU k hk⟩ :=
    hmatch j k x ⟨x.property, hWU j hj, hWU k hk⟩ (hWN j k ⟨hj,hk⟩)
  have hP (j k l : J) : ∀ᶠ x in 𝓝ˢ (C ∩ (W j ∩ W k ∩ W l)),
      g j k x * g k l x = g j l x := by
    rw [eventually_nhdsSet_iff_forall]
    intro p hp
    have hjk := Ueda.locallyConstant_on_open_eventually_eq (W j ∩ W k)
      ((hWo j).inter (hWo k)) (g j k) (hlocW j k) p ⟨hp.2.1.1,hp.2.1.2⟩
    have hkl := Ueda.locallyConstant_on_open_eventually_eq (W k ∩ W l)
      ((hWo k).inter (hWo l)) (g k l) (hlocW k l) p ⟨hp.2.1.2,hp.2.2⟩
    have hjl := Ueda.locallyConstant_on_open_eventually_eq (W j ∩ W l)
      ((hWo j).inter (hWo l)) (g j l) (hlocW j l) p ⟨hp.2.1.1,hp.2.2⟩
    have hpc : g j k p * g k l p = g j l p := by
      rw [hmatchW j k ⟨p,hp.1⟩ hp.2.1.1 hp.2.1.2,
        hmatchW k l ⟨p,hp.1⟩ hp.2.1.2 hp.2.2,
        hmatchW j l ⟨p,hp.1⟩ hp.2.1.1 hp.2.2]
      exact t.law V j k l ⟨p,hp.1⟩ (hWU j hp.2.1.1) (hWU k hp.2.1.2) (hWU l hp.2.2)
    filter_upwards [hjk,hkl,hjl] with x hxjk hxkl hxjl
    rw [hxjk,hxkl,hxjl]
    exact hpc
  obtain ⟨D,hDo,hDW,hcoverD,hlawD⟩ :=
    Ueda.finite_open_gluing_of_eventual_triple_properties C hC W hWo hcoverW
      (fun j k l x => g j k x * g k l x = g j l x) hP
  let s : Cocycle D := ⟨fun j k => ⟨fun x => g j k x,
    (hlocW j k).comp_continuous (continuous_subtypeVal.subtype_mk
      (fun x => ⟨hDW j x.property.1,hDW k x.property.2⟩))⟩,
    fun j k l x hj hk hl => hlawD j k l x ⟨⟨hj,hk⟩,hl⟩⟩
  refine ⟨{
    domain := D
    isOpen := hDo
    source := id
    subordinate := fun j => (hDW j).trans (hWU j)
    covers := hcoverD
    transition := s
    agrees := ?_ },rfl⟩
  intro j k x hj hk
  change s.toComplex D j k (x : X) = t.toComplex V j k x
  rw [s.toComplex_on D j k x hj hk,
    t.toComplex_on V j k x (hWU j (hDW j hj)) (hWU k (hDW k hk))]
  exact congrArg (fun z : Circle => (z : ℂ))
    (hmatchW j k x (hDW j hj) (hDW k hk))

end
end Ueda.Flat
