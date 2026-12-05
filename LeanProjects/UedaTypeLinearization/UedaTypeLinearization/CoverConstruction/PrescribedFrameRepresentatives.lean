module

public import UedaTypeLinearization.CoverConstruction.ConormalFrameLifting

/-!
# Actual holomorphic representatives of a prescribed conormal germ

Starting with an ordinary defining generator and a rank-one conormal frame
at a point, we construct a nowhere-zero holomorphic multiplier on an open
neighbourhood. Its product with the original function induces that frame
germ, and generates the same defining ideals throughout the neighbourhood.

This is a local germ-lifting theorem. A coherent sheaf of frames and its
finite simultaneous choice, including the singular-index conditions, are
not inferred from an arbitrary unrelated family of point frames.
-/

@[expose] public section
open Set Filter
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section

variable {E X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

/-- An actual open neighbourhood and an actual holomorphic unit on it.
This is an output of the existence theorem below. -/
structure UnitMultipleNeighborhood (V : Set X) (p : X) where
  domain : Set X
  isOpen : IsOpen domain
  point_mem : p ∈ domain
  subset : domain ⊆ V
  factor : X → ℂ
  holomorphic : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ factor domain
  nonzero : ∀ x ∈ domain, factor x ≠ 0

namespace UnitMultipleNeighborhood

variable {V : Set X} {p : X} (A : UnitMultipleNeighborhood (E := E) V p)

def factorGerm (q : X) (hq : q ∈ A.domain) : HolomorphicAlong 𝓘(ℂ, E) {q} :=
  Main.scalarPointGerm A.domain A.isOpen A.factor A.holomorphic q hq

theorem factorGerm_isUnit (q : X) (hq : q ∈ A.domain) : IsUnit (A.factorGerm q hq) := by
  apply isUnit_holomorphicAlong_of_value_ne_zero 𝓘(ℂ, E) q
  exact A.nonzero q hq

def normalFunction (g : X → ℂ) : X → ℂ := fun x => A.factor x * g x

theorem normal_holomorphic (g : X → ℂ)
    (hg : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ g V) :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (A.normalFunction g) A.domain :=
  A.holomorphic.mul (hg.mono A.subset)

def normalGerm (g : X → ℂ) (hg : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ g V)
    (q : X) (hq : q ∈ A.domain) : HolomorphicAlong 𝓘(ℂ, E) {q} :=
  Main.scalarPointGerm A.domain A.isOpen (A.normalFunction g) (A.normal_holomorphic g hg) q hq

theorem normalGerm_eq (hV : IsOpen V) (g : X → ℂ)
    (hg : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ g V) (q : X) (hq : q ∈ A.domain) :
    A.normalGerm g hg q hq = A.factorGerm q hq *
      Main.scalarPointGerm V hV g hg q (A.subset hq) := by
  apply Subtype.ext
  rfl

/-- Generation is retained at every centre point of the new open set. -/
theorem generates (Z : Set X) (hV : IsOpen V) (g : X → ℂ)
    (hg : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ g V)
    (hgen : ∀ q (hq : q ∈ Z ∩ V),
      Ideal.span {Main.scalarPointGerm V hV g hg q hq.2} = centerStalkIdeal 𝓘(ℂ, E) Z q)
    (q : X) (hq : q ∈ Z ∩ A.domain) :
    Ideal.span {A.normalGerm g hg q hq.2} = centerStalkIdeal 𝓘(ℂ, E) Z q := by
  rw [A.normalGerm_eq hV g hg, Ideal.span_singleton_mul_left_unit (A.factorGerm_isUnit q hq.2)]
  exact hgen q ⟨hq.1, A.subset hq.2⟩

theorem zero_iff (Z : Set X) (g : X → ℂ)
    (hzero : ∀ x ∈ V, g x = 0 ↔ x ∈ Z) (q : X) (hq : q ∈ A.domain) :
    A.normalFunction g q = 0 ↔ q ∈ Z := by
  simp only [normalFunction, mul_eq_zero, A.nonzero q hq, false_or]
  exact hzero q (A.subset hq)

end UnitMultipleNeighborhood

/-- A unit of the actual point ring has a nowhere-zero holomorphic
representative on an open subset of any prescribed neighbourhood. -/
theorem exists_unitMultipleNeighborhood (V : Set X) (hV : IsOpen V)
    (p : X) (hp : p ∈ V) (u : (HolomorphicAlong 𝓘(ℂ, E) {p})ˣ) :
    ∃ A : UnitMultipleNeighborhood (E := E) V p,
      A.factorGerm p A.point_mem = (u : HolomorphicAlong 𝓘(ℂ, E) {p}) := by
  let q : HolomorphicAlong 𝓘(ℂ, E) {p} := u
  obtain ⟨a, ha, hahol⟩ := q.property
  have ha0 : a p ≠ 0 := by
    have hq := u.isUnit.map (holomorphicValue 𝓘(ℂ, E) p (mem_singleton p))
    rw [holomorphicValue_representative 𝓘(ℂ, E) q a ha p (mem_singleton p)] at hq
    exact hq.ne_zero
  have hhol : ∀ᶠ x in 𝓝 p, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ a x := by
    simpa only [nhdsSet_singleton] using hahol
  have hne : ∀ᶠ x in 𝓝 p, a x ≠ 0 := hhol.self_of_nhds.continuousAt.eventually_ne ha0
  have hN : ∀ᶠ x in 𝓝 p, x ∈ V ∧ ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ a x ∧ a x ≠ 0 := by
    filter_upwards [hV.mem_nhds hp, hhol, hne] with x hx hh hn
    exact ⟨hx, hh, hn⟩
  obtain ⟨W, hWsub, hW, hpW⟩ := mem_nhds_iff.mp hN
  let A : UnitMultipleNeighborhood (E := E) V p := {
    domain := W
    isOpen := hW
    point_mem := hpW
    subset := fun _ hx => (hWsub hx).1
    factor := a
    holomorphic := fun _ hx => (hWsub hx).2.1.contMDiffWithinAt
    nonzero := fun _ hx => (hWsub hx).2.2
  }
  refine ⟨A, ?_⟩
  apply Subtype.ext
  exact ha

/-- A prescribed frame of the actual conormal stalk produces an honest
defining-function germ. It is not a new assumption that a suitable unit
ratio or a suitable defining-function lift exists. -/
theorem exists_local_generator_inducing_conormal_frame
    (Z V : Set X) (hV : IsOpen V) (g : X → ℂ)
    (hg : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ g V) (p : X) (hp : p ∈ Z ∩ V)
    (hgen : Ideal.span {Main.scalarPointGerm V hV g hg p hp.2} =
      centerStalkIdeal 𝓘(ℂ, E) Z p)
    (F : ConormalFrame (centerStalkIdeal 𝓘(ℂ, E) Z p)) :
    ∃ A : UnitMultipleNeighborhood (E := E) V p,
      ∃ hmem : A.normalGerm g hg p A.point_mem ∈ centerStalkIdeal 𝓘(ℂ, E) Z p,
        (centerStalkIdeal 𝓘(ℂ, E) Z p).toCotangent
          ⟨A.normalGerm g hg p A.point_mem, hmem⟩ = F 1 := by
  let I := centerStalkIdeal 𝓘(ℂ, E) Z p
  have hI : I ≠ ⊤ := ne_top_of_le_ne_top
    (holomorphicVanishingIdeal_point_ne_top 𝓘(ℂ, E) p)
    (centerStalkIdeal_le_maximal 𝓘(ℂ, E) Z p hp.1)
  obtain ⟨u, hu⟩ := exists_unit_lifting_conormal_frame I hI
    (Main.scalarPointGerm V hV g hg p hp.2) hgen F
  obtain ⟨A, hA⟩ := exists_unitMultipleNeighborhood V hV p hp.2 u
  have heq : A.normalGerm g hg p A.point_mem =
      (u : HolomorphicAlong 𝓘(ℂ, E) {p}) * Main.scalarPointGerm V hV g hg p hp.2 := by
    rw [A.normalGerm_eq hV g hg, hA]
  have hmem : A.normalGerm g hg p A.point_mem ∈ I := by
    rw [heq]
    apply I.mul_mem_left
    change Main.scalarPointGerm V hV g hg p hp.2 ∈ centerStalkIdeal 𝓘(ℂ, E) Z p
    rw [← hgen]
    exact Ideal.subset_span (mem_singleton _)
  refine ⟨A, hmem, ?_⟩
  convert hu using 1
  exact congrArg I.toCotangent (Subtype.ext heq)

end
end Ueda
