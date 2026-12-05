module

public import UedaTypeLinearization.CoverConstruction.CoherentFrameLifts
public import UedaTypeLinearization.CoverConstruction.FinitePrescribedRefinement

/-! From genuine conormal sheaf frames and ordinary local equations to
a finite auxiliary defining system, retaining the original frame labels
and the uniqueness of every distinguished singular-point index. -/

@[expose] public section
open Set Filter TopologicalSpace CategoryTheory Opposite
 open scoped Topology Manifold ContDiff
namespace Ueda.Conormal
noncomputable section

variable {E X Λ J K : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

/-- Output data; none of these chosen functions are an input to the
existence theorem. The source map refers to the fixed original frames. -/
structure FramedAuxiliaryCover (Z : Set X) (p : J → X)
    (V : Λ → Set X) (hV : ∀ a, IsOpen (V a))
    (F : ∀ a, Frame (E := E) Z (centerOpen Z (V a) (hV a))) (K : Type)
    extends Cover.SingularPreservingRefinement Z p V K where
  func : K → X → ℂ
  holomorphic : ∀ k, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (func k) (domain k)
  zero_iff : ∀ k q, q ∈ domain k → (func k q = 0 ↔ q ∈ Z)
  induces : ∀ k q (hq : q ∈ Z ∩ domain k),
    conormalClassOfFunction Z (domain k) (isOpen k) (func k) (holomorphic k)
      (fun q hq => (zero_iff k q hq.2).mpr hq.1) q hq =
      (F (source k)).atPoint ⟨⟨q, hq.1⟩, subordinate k hq.2⟩ 1
  generates : ∀ k q (hq : q ∈ Z ∩ domain k),
    Ideal.span {Main.scalarPointGerm (domain k) (isOpen k) (func k) (holomorphic k) q hq.2} =
      centerStalkIdeal 𝓘(ℂ, E) Z q

theorem exists_finite_framedAuxiliaryCover [T2Space X] [Fintype J]
    (Z : Set X) (hZ : IsCompact Z) (p : J → X) (hp : Function.Injective p)
    (hpZ : ∀ j, p j ∈ Z) (V : Λ → Set X) (hV : ∀ a, IsOpen (V a))
    (hcover : Z ⊆ ⋃ a, V a)
    (F : ∀ a, Frame (E := E) Z (centerOpen Z (V a) (hV a)))
    (hdef : ∀ q : Z, Nonempty (DefiningEquationAt (E := E) Z q)) :
    ∃ t : Finset (Σ a : Λ, ↥(Z ∩ V a)),
      Nonempty (FramedAuxiliaryCover Z p V hV F (J ⊕ ↥t)) := by
  classical
  let A := Σ a : Λ, ↥(Z ∩ V a)
  let D : ∀ i : A, DefiningEquationAt (E := E) Z ⟨i.2.val, i.2.property.1⟩ :=
    fun i => (Classical.choice (hdef ⟨i.2.val, i.2.property.1⟩)).restrict (V i.1) (hV i.1) i.2.property.2
  let q : ∀ i : A, centerOpen Z (V i.1) (hV i.1) :=
    fun i => ⟨⟨i.2.val, i.2.property.1⟩, i.2.property.2⟩
  let L : ∀ i : A, FrameLift (F i.1) (q i) (D i) :=
    fun i => Classical.choice (exists_frameLift (F i.1) (q i) (D i))
  let U : A → Set X := fun i => (L i).unit.domain
  have hU : ∀ i, IsOpen (U i) := fun i => (L i).unit.isOpen
  have hUV : ∀ i, U i ⊆ V i.1 := fun i x hx => ((L i).unit.subset hx).2
  have hcov : Z ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hcover hx)
    exact mem_iUnion.mpr ⟨⟨a, ⟨x, hx, ha⟩⟩, (L ⟨a, ⟨x, hx, ha⟩⟩).unit.point_mem⟩
  obtain ⟨t, ⟨B⟩⟩ := Cover.exists_finite_singularPreservingRefinement Z hZ p hp hpZ U hU hcov
  refine ⟨t, ⟨{
    domain := B.domain
    source := fun k => (B.source k).1
    isOpen := B.isOpen
    subordinate := fun k => (B.subordinate k).trans (hUV (B.source k))
    covers := B.covers
    singularIndex := B.singularIndex
    singularIndex_injective := B.singularIndex_injective
    singular_disjoint := B.singular_disjoint
    singular_mem_iff := B.singular_mem_iff
    func := fun k => (L (B.source k)).unit.normalFunction (D (B.source k)).func
    holomorphic := fun k => ((L (B.source k)).unit.normal_holomorphic
      (D (B.source k)).func (D (B.source k)).holomorphic).mono (B.subordinate k)
    zero_iff := fun k x hx => (L (B.source k)).zero_iff x (B.subordinate k hx)
    induces := ?_
    generates := ?_
  }⟩⟩
  · intro k x hx
    exact (L (B.source k)).induces x ⟨hx.1, B.subordinate k hx.2⟩
  · intro k x hx
    exact (L (B.source k)).generates x ⟨hx.1, B.subordinate k hx.2⟩

namespace FramedAuxiliaryCover
variable {Z : Set X} {p : J → X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {F : ∀ a, Frame (E := E) Z (centerOpen Z (V a) (hV a))}
  (A : FramedAuxiliaryCover Z p V hV F K)

/-- Frame transitions in the actual conormal stalks force the same
chosen ambient defining functions to agree to first order. -/
theorem firstOrder
    (T : Λ → Λ → X → ℂ)
    (hframe : ∀ a b x (hx : x ∈ Z ∩ (V a ∩ V b)),
      (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, E) Z x)
        (holomorphicConstant 𝓘(ℂ, E) ({x} : Set X) (T a b x))) •
          (F b).atPoint ⟨⟨x, hx.1⟩, hx.2.2⟩ 1 =
        (F a).atPoint ⟨⟨x, hx.1⟩, hx.2.1⟩ 1)
    (i j : K) (x : X) (hx : x ∈ Z ∩ (A.domain i ∩ A.domain j)) :
    holomorphicConstant 𝓘(ℂ, E) ({x} : Set X) (T (A.source i) (A.source j) x) *
        Main.scalarPointGerm (A.domain j) (A.isOpen j) (A.func j) (A.holomorphic j) x hx.2.2 -
      Main.scalarPointGerm (A.domain i) (A.isOpen i) (A.func i) (A.holomorphic i) x hx.2.1 ∈
        centerStalkIdeal 𝓘(ℂ, E) Z x ^ 2 := by
  have hz : ∀ k q, q ∈ Z ∩ A.domain k → A.func k q = 0 :=
    fun k q hq => (A.zero_iff k q hq.2).mpr hq.1
  apply (conormal_transition_iff (centerStalkIdeal 𝓘(ℂ, E) Z x)
    ⟨_, scalarPointGerm_mem_center_of_vanishing Z (A.domain i) (A.isOpen i)
      (A.func i) (A.holomorphic i) (hz i) x ⟨hx.1, hx.2.1⟩⟩
    ⟨_, scalarPointGerm_mem_center_of_vanishing Z (A.domain j) (A.isOpen j)
      (A.func j) (A.holomorphic j) (hz j) x ⟨hx.1, hx.2.2⟩⟩ _).mp
  change _ • conormalClassOfFunction Z (A.domain j) (A.isOpen j) (A.func j)
      (A.holomorphic j) (hz j) x ⟨hx.1, hx.2.2⟩ =
    conormalClassOfFunction Z (A.domain i) (A.isOpen i) (A.func i)
      (A.holomorphic i) (hz i) x ⟨hx.1, hx.2.1⟩
  rw [A.induces j x ⟨hx.1, hx.2.2⟩, A.induces i x ⟨hx.1, hx.2.1⟩]
  exact hframe (A.source i) (A.source j) x
    ⟨hx.1, A.subordinate i hx.2.1, A.subordinate j hx.2.2⟩

def tuple (k : K) (x : X) : EuclideanSpace ℂ (Fin 1) :=
  WithLp.toLp 2 (fun _ => A.func k x)

theorem tuple_holomorphic (k : K) :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ (Fin 1)) ∞ (A.tuple k) (A.domain k) := by
  have hpi : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Fin 1 → ℂ) ∞
      (fun x _ => A.func k x) (A.domain k) :=
    contMDiffOn_pi_module_iff.mpr (fun _ => A.holomorphic k)
  let L : (Fin 1 → ℂ) →L[ℂ] EuclideanSpace ℂ (Fin 1) :=
    (WithLp.linearEquiv 2 ℂ (Fin 1 → ℂ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact L.contMDiff.comp_contMDiffOn hpi

theorem tuple_generates (k : K) (q : X) (hq : q ∈ Z ∩ A.domain k) :
    Ideal.span (Set.range (manifoldPointCoordinates (A.domain k) (A.isOpen k)
      (A.tuple k) (A.tuple_holomorphic k) q hq.2)) = centerStalkIdeal 𝓘(ℂ, E) Z q := by
  rw [framePointCoordinate_range]
  exact A.generates k q hq

/-- The original scalar transitions, reindexed on the selected cover. -/
def matrixTransition (T : Λ → Λ → X → ℂ) (i j : K)
    (q : StalkOverlapPoints Z A.domain i j) : Matrix (Fin 1) (Fin 1) ℂ :=
  fun _ _ => T (A.source i) (A.source j) q

/-- The constructed functions enter the existing Round16 type-one
system without a separate assumption of generation or first-order error. -/
theorem hasType_one (T : Λ → Λ → X → ℂ)
    (hframe : ∀ a b x (hx : x ∈ Z ∩ (V a ∩ V b)),
      (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, E) Z x)
        (holomorphicConstant 𝓘(ℂ, E) ({x} : Set X) (T a b x))) •
          (F b).atPoint ⟨⟨x, hx.1⟩, hx.2.2⟩ 1 =
        (F a).atPoint ⟨⟨x, hx.1⟩, hx.2.1⟩ 1) :
    HasType (fixedSectionStalkCover 𝓘(ℂ, E) Z A.domain A.isOpen (A.matrixTransition T)) 1
      (sectionPolynomialSystem Z A.domain A.isOpen (A.matrixTransition T)
        A.tuple A.tuple_holomorphic) := by
  apply prescribed_firstOrder_hasType Z A.domain A.isOpen (A.matrixTransition T)
    A.tuple A.tuple_holomorphic A.tuple_generates
  intro i j q o
  have ho : o = 0 := Subsingleton.elim _ _
  subst o
  simp only [Fin.sum_univ_one]
  exact A.firstOrder T hframe i j q q.property

end FramedAuxiliaryCover
end
end Ueda.Conormal
