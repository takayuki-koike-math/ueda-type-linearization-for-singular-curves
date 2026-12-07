module
public import UedaTypeLinearization.Background.FiniteSimplicialHomology
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

/-! A finite simplicial realization in barycentric coordinates and its
actual open-star cover. Nonempty finite intersections are contracted by
explicit affine homotopies. No homology or character conclusion is part
of the definition of triangulation. -/
@[expose] public section
open Set
namespace Ueda.Simplicial
noncomputable section
variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n))

def support (w : Fin n → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => w i ≠ 0)

@[simp] theorem mem_support (w : Fin n → ℝ) (i : Fin n) :
    i ∈ support w ↔ w i ≠ 0 := by classical simp [support]

def realizationSet : Set (Fin n → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ support w ∈ K.faces}
abbrev Realization := ↥(realizationSet K)

theorem support_nonempty {w : Fin n → ℝ} (hw : (∑ i, w i) = 1) :
    (support w).Nonempty := by
  classical
  by_contra h
  have he : ∀ i, w i = 0 := by
    intro i
    by_contra hi
    exact h ⟨i, (mem_support w i).mpr hi⟩
  simp only [he, Finset.sum_const_zero] at hw
  norm_num at hw

theorem mix_mem {x y : Fin n → ℝ} (hx : x ∈ realizationSet K)
    (hy : y ∈ realizationSet K) (hxy : support x ⊆ support y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • x + b • y ∈ realizationSet K := by
  classical
  have hsum : (∑ i, (a • x + b • y) i) = 1 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2.1, hy.2.1, mul_one, hab]
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)),
    hsum, (K.isRelLowerSet_faces hy.2.2).2 ?_ (support_nonempty hsum)⟩
  intro i hi
  by_contra hiy
  have hy0 : y i = 0 := by simpa only [mem_support, not_not] using hiy
  have hx0 : x i = 0 := by
    by_contra hix
    exact hiy (hxy ((mem_support x i).mpr hix))
  simpa [hx0, hy0] using hi

def center (s : Finset (Fin n)) : Fin n → ℝ := by
  classical
  exact fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0

theorem center_pos {s : Finset (Fin n)} (hs : s.Nonempty) {i : Fin n} (hi : i ∈ s) :
    0 < center s i := by
  classical
  have hp : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  simp only [center, if_pos hi]
  positivity

theorem support_center {s : Finset (Fin n)} (hs : s.Nonempty) : support (center s) = s := by
  classical
  ext i
  by_cases hi : i ∈ s
  · simp only [mem_support, hi, iff_true]
    exact (center_pos hs hi).ne'
  · simp [center, hi]

theorem center_mem {s : Finset (Fin n)} (hs : s ∈ K.faces) : center s ∈ realizationSet K := by
  classical
  have hn := (K.isRelLowerSet_faces hs).1
  have hp : (s.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hn).ne'
  refine ⟨?_, ?_, by simpa only [support_center hn] using hs⟩
  · intro i
    unfold center
    split_ifs <;> positivity
  · simp [center, Finset.sum_ite_mem, hp]

def starIntersection (s : Finset (Fin n)) : Set (Realization K) :=
  {w | ∀ i ∈ s, 0 < w.val i}
def star (i : Fin n) : Set (Realization K) := {w | 0 < w.val i}

theorem star_isOpen (i : Fin n) : IsOpen (star K i) :=
  isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)

theorem stars_cover (w : Realization K) : ∃ i, w ∈ star K i := by
  obtain ⟨i, hi⟩ := support_nonempty w.property.2.1
  exact ⟨i, lt_of_le_of_ne (w.property.1 i) ((mem_support w.val i).mp hi).symm⟩

theorem starIntersection_face {s : Finset (Fin n)} (hs : s.Nonempty)
    (hne : (starIntersection K s).Nonempty) : s ∈ K.faces := by
  obtain ⟨w, hw⟩ := hne
  exact (K.isRelLowerSet_faces w.property.2.2).2
    (fun i hi => (mem_support w.val i).mpr (hw i hi).ne') hs

def ambientStar (s : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {w | w ∈ realizationSet K ∧ ∀ i ∈ s, 0 < w i}

theorem center_mem_ambientStar {s : Finset (Fin n)} (hs : s ∈ K.faces) :
    center s ∈ ambientStar K s :=
  ⟨center_mem K hs, fun _ hi => center_pos (K.isRelLowerSet_faces hs).1 hi⟩

theorem ambientStar_starConvex {s : Finset (Fin n)} (hs : s ∈ K.faces) :
    StarConvex ℝ (center s) (ambientStar K s) := by
  intro y hy a b ha hb hab
  have hn := (K.isRelLowerSet_faces hs).1
  refine ⟨mix_mem K (center_mem K hs) hy.1 ?_ ha hb hab, ?_⟩
  · rw [support_center hn]
    exact fun i hi => (mem_support y i).mpr (hy.2 i hi).ne'
  · intro i hi
    change 0 < a * center s i + b * y i
    have hc := center_pos hn hi
    have hyi := hy.2 i hi
    rcases eq_or_lt_of_le ha with h | h
    · have hb1 : b = 1 := by linarith
      simp only [← h, zero_mul, hb1, one_mul, zero_add]
      exact hyi
    · exact add_pos_of_pos_of_nonneg (mul_pos h hc) (mul_nonneg hb hyi.le)

def starIntersectionHomeomorph (s : Finset (Fin n)) :
    starIntersection K s ≃ₜ ambientStar K s where
  toFun w := ⟨w.val.val, w.val.property, w.property⟩
  invFun w := ⟨⟨w.val, w.property.1⟩, w.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem starIntersection_contractible {s : Finset (Fin n)} (hs : s ∈ K.faces) :
    ContractibleSpace (starIntersection K s) := by
  letI := (ambientStar_starConvex K hs).contractibleSpace
    ⟨center s, center_mem_ambientStar K hs⟩
  exact (starIntersectionHomeomorph K s).contractibleSpace

theorem nonempty_starIntersection_contractible {s : Finset (Fin n)} (hs : s.Nonempty)
    (hne : (starIntersection K s).Nonempty) : ContractibleSpace (starIntersection K s) :=
  starIntersection_contractible K (starIntersection_face K hs hne)

end
end Ueda.Simplicial

namespace Ueda.Topology
/-- An ordinary finite triangulation, containing only a finite complex
and a homeomorphism to its barycentric realization. -/
structure FiniteTriangulation (X : Type) [TopologicalSpace X] where
  vertices : ℕ
  complex : AbstractSimplicialComplex (Fin vertices)
  equiv : X ≃ₜ Simplicial.Realization complex
end Ueda.Topology
