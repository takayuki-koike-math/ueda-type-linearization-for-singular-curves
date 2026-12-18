module
public import ANNS.ChapterI.TriangulatedGoodCover
public import UedaTypeLinearization.Background.FiniteTriangulationStars

@[expose] public section

/-! Convert an existing ANNS triangulation to Ueda's finite model on a compact space.
The unused coordinates of the ANNS ambient space can be dropped and restored by zero. -/

noncomputable section
open scoped Classical
open ANNS.SimplicialStars
namespace Ueda.Topology

namespace Reindex
variable {ι : Type} {n : ℕ} (K : PreAbstractSimplicialComplex ι) (e : Fin n ≃ Vertex K)

def idx : Fin n ↪ ι :=
  ⟨fun j => (e j).val, fun _ _ h => e.injective (Subtype.ext h)⟩

theorem idx_symm (i : ι) (h : ({i} : Finset ι) ∈ K.faces) :
    idx K e (e.symm ⟨i, h⟩) = i := by
  exact congrArg (fun v : Vertex K => v.val) (e.apply_symm_apply ⟨i, h⟩)

def complex : AbstractSimplicialComplex (Fin n) where
  faces := {s | s.map (idx K e) ∈ K.faces}
  isRelLowerSet_faces := by
    intro s hs
    change s.map (idx K e) ∈ K.faces at hs
    refine ⟨by simpa only [Finset.map_nonempty] using (K.isRelLowerSet_faces hs).1, ?_⟩
    intro t ht hne
    apply (K.isRelLowerSet_faces hs).2
    · simpa only [Finset.map_subset_map] using ht
    · simpa only [Finset.map_nonempty] using hne
  singleton_mem := by
    intro j
    change ({j} : Finset (Fin n)).map (idx K e) ∈ K.faces
    rw [Finset.map_singleton]
    exact (e j).property

theorem vertex_of_mem {s : Finset ι} (hs : s ∈ K.faces) {i : ι} (hi : i ∈ s) :
    ({i} : Finset ι) ∈ K.faces :=
  (K.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.mpr hi) (Finset.singleton_nonempty _)

theorem restrict_mem (x : realization K) :
    (fun j => x.val (idx K e j)) ∈ Simplicial.realizationSet (complex K e) := by
  obtain ⟨s, hs, hx⟩ := x.property
  have hsub : s ⊆ Finset.univ.map (idx K e) := by
    intro i hi
    exact Finset.mem_map.mpr ⟨_, Finset.mem_univ _, idx_symm K e i (vertex_of_mem K hs hi)⟩
  have hsum : (∑ j, x.val (idx K e j)) = 1 := by
    calc
      _ = ∑ i ∈ Finset.univ.map (idx K e), x.val i := (Finset.sum_map _ _ x.val).symm
      _ = ∑ i ∈ s, x.val i := (Finset.sum_subset hsub (fun i _ h => hx.2.1 i h)).symm
      _ = 1 := hx.2.2
  refine ⟨fun j => hx.1 _, hsum, ?_⟩
  change (Simplicial.support (fun j => x.val (idx K e j))).map (idx K e) ∈ K.faces
  apply (K.isRelLowerSet_faces hs).2
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    by_contra h
    exact (Simplicial.mem_support _ j).mp hj (hx.2.1 _ h)
  · rw [Finset.map_nonempty]
    exact Simplicial.support_nonempty hsum

def extend (w : Fin n → ℝ) (i : ι) : ℝ :=
  if h : ({i} : Finset ι) ∈ K.faces then w (e.symm ⟨i,h⟩) else 0

theorem extend_idx (w : Fin n → ℝ) (j : Fin n) : extend K e w (idx K e j) = w j := by
  unfold extend
  rw [dite_eq_left (show ({idx K e j} : Finset ι) ∈ K.faces from (e j).property)]
  change w (e.symm (e j)) = w j
  rw [e.symm_apply_apply]

theorem extend_mem (w : Simplicial.Realization (complex K e)) :
    extend K e w.val ∈ realization K := by
  refine ⟨(Simplicial.support w.val).map (idx K e), w.property.2.2, ?_, ?_, ?_⟩
  · intro i
    unfold extend
    split
    · exact w.property.1 _
    · exact le_rfl
  · intro i hi
    unfold extend
    split
    · rename_i h
      by_contra hn
      exact hi (Finset.mem_map.mpr ⟨_, (Simplicial.mem_support w.val _).mpr hn, idx_symm K e i h⟩)
    · rfl
  · rw [Finset.sum_map]
    simp only [extend_idx]
    refine Eq.trans (Finset.sum_subset (Finset.subset_univ _) ?_) w.property.2.1
    intro j _ hj
    by_contra hn
    exact hj ((Simplicial.mem_support w.val j).mpr hn)

def homeo : realization K ≃ₜ Simplicial.Realization (complex K e) where
  toFun x := ⟨_, restrict_mem K e x⟩
  invFun w := ⟨_, extend_mem K e w⟩
  left_inv := by
    intro x
    apply Subtype.ext
    funext i
    change extend K e (fun j => x.val (idx K e j)) i = x.val i
    unfold extend
    split
    · rename_i h
      exact congrArg x.val (idx_symm K e i h)
    · rename_i h
      obtain ⟨s, hs, hx⟩ := x.property
      exact (hx.2.1 i (fun hi => h (vertex_of_mem K hs hi))).symm
  right_inv := by
    intro w
    exact Subtype.ext (funext (extend_idx K e w.val))
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun j => (continuous_apply (idx K e j)).comp continuous_subtypeVal
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    by_cases h : ({i} : Finset ι) ∈ K.faces
    · simp only [extend, dite_eq_left h]
      exact (continuous_apply _).comp continuous_subtypeVal
    · simp only [extend, dite_eq_right h]
      exact continuous_const
end Reindex

theorem finiteTriangulation_of_triangulable {X : Type} [TopologicalSpace X] [CompactSpace X]
    (h : ANNS.SimplicialStars.Triangulable X) : Nonempty (FiniteTriangulation X) := by
  obtain ⟨ι, ⟨T⟩⟩ := h
  let _ : Finite T.Vertex := T.finite_vertices
  let _ := Fintype.ofFinite T.Vertex
  let e := (Fintype.equivFin T.Vertex).symm
  exact ⟨⟨Fintype.card T.Vertex, Reindex.complex T.complex e,
    T.homeomorph.trans (Reindex.homeo T.complex e)⟩⟩

end Ueda.Topology

#print axioms Ueda.Topology.finiteTriangulation_of_triangulable
