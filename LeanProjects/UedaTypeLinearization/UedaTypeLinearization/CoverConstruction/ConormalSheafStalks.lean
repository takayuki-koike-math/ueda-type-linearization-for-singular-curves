module

public import UedaTypeLinearization.CoverConstruction.ConormalSheafModel

/-! The actual sheaf stalk maps to I_p/I_p². Surjectivity comes from
representing an ideal germ by a holomorphic function vanishing along C.
Injectivity uses the proved propagation of conormal equality under a
local principal defining equation. Neither is assumed as background. -/

@[expose] public section
open Set Filter TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Conormal
noncomputable section

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

theorem exists_representative_of_pointClass (Z : Set X) (p : Z)
    (v : PointModule (E := E) Z p) :
    ∃ (V : Set X) (hV : IsOpen V) (hp : (p : X) ∈ V) (f : X → ℂ)
      (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f V)
      (hz : ∀ q ∈ Z ∩ V, f q = 0),
      conormalClassOfFunction Z V hV f hf hz p ⟨p.property, hp⟩ = v := by
  let I := centerStalkIdeal 𝓘(ℂ, E) Z (p : X)
  obtain ⟨a, ha⟩ := I.toCotangent_surjective v
  obtain ⟨f, hrep, hhol⟩ := a.val.property
  have hh : ∀ᶠ q in 𝓝 (p : X), ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ f q := by
    simpa only [nhdsSet_singleton] using hhol
  have hz : ∀ᶠ q in 𝓝 (p : X), q ∈ Z → f q = 0 :=
    eventually_nhdsWithin_iff.mp
      ((mem_centerStalkIdeal_representative 𝓘(ℂ, E) Z p a.val f hrep).mp a.property)
  obtain ⟨V, hsub, hV, hpV⟩ := mem_nhds_iff.mp (hh.and hz)
  have hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f V :=
    fun q hq => (hsub hq).1.contMDiffWithinAt
  have hfz : ∀ q ∈ Z ∩ V, f q = 0 := fun q hq => (hsub hq.2).2 hq.1
  refine ⟨V, hV, hpV, f, hf, hfz, ?_⟩
  change I.toCotangent _ = v
  rw [← ha]
  apply congrArg I.toCotangent
  apply Subtype.ext
  apply Subtype.ext
  exact hrep

def stalkToPoint (Z : Set X) (p : Z) :
    (sheaf (E := E) Z).presheaf.stalk p → PointModule (E := E) Z p :=
  TopCat.stalkToFiber (representedLocal (E := E) Z) p

theorem stalkToPoint_surjective (Z : Set X) (p : Z) :
    Function.Surjective (stalkToPoint (E := E) Z p) := by
  apply TopCat.stalkToFiber_surjective
  intro v
  obtain ⟨V, hV, hp, f, hf, hz, heq⟩ := exists_representative_of_pointClass Z p v
  let U := centerOpen Z V hV
  let A : Representative (E := E) Z U := {
    domain := V
    isOpen := hV
    contains q := q.property
    func := f
    holomorphic := hf
    vanishes := hz
  }
  exact ⟨⟨U, hp⟩, A.value, A.toSection.property, heq⟩

/-- Ordinary local principal-ideal data, independent of any prescribed frame. -/
structure PrincipalEquationAt (Z : Set X) (p : Z) where
  domain : Set X
  isOpen : IsOpen domain
  point_mem : (p : X) ∈ domain
  func : X → ℂ
  holomorphic : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ func domain
  vanishes : ∀ q ∈ Z ∩ domain, func q = 0
  generates : Ideal.span {Main.scalarPointGerm domain isOpen func holomorphic p point_mem} =
    centerStalkIdeal 𝓘(ℂ, E) Z (p : X)

/-- Equality of section values in the actual conormal module is equality
on a neighbourhood. This proves injectivity of stalk evaluation below. -/
theorem Section.eq_near_of_value_eq {Z : Set X} {U V : Opens Z}
    (s : Section (E := E) Z U) (t : Section (E := E) Z V)
    (p : Z) (hpU : p ∈ U) (hpV : p ∈ V)
    (D : PrincipalEquationAt (E := E) Z p)
    (heq : s.val ⟨p, hpU⟩ = t.val ⟨p, hpV⟩) :
    ∃ (W : Set X) (hW : IsOpen W), (p : X) ∈ W ∧
      ∃ (hWU : ∀ q (hq : q ∈ Z ∩ W), (⟨q, hq.1⟩ : Z) ∈ U)
        (hWV : ∀ q (hq : q ∈ Z ∩ W), (⟨q, hq.1⟩ : Z) ∈ V),
        ∀ q (hq : q ∈ Z ∩ W), s.val ⟨⟨q, hq.1⟩, hWU q hq⟩ =
          t.val ⟨⟨q, hq.1⟩, hWV q hq⟩ := by
  obtain ⟨A⟩ := s.exists_nearRepresentative ⟨p, hpU⟩
  obtain ⟨B⟩ := t.exists_nearRepresentative ⟨p, hpV⟩
  let G := A.domain ∩ B.domain ∩ D.domain
  have hG : IsOpen G := (A.isOpen.inter B.isOpen).inter D.isOpen
  have hpG : (p : X) ∈ G := ⟨⟨A.point_mem, B.point_mem⟩, D.point_mem⟩
  have hGA : G ⊆ A.domain := fun _ h => h.1.1
  have hGB : G ⊆ B.domain := fun _ h => h.1.2
  have hGD : G ⊆ D.domain := inter_subset_right
  have hg := D.holomorphic.mono hGD
  have hs := A.holomorphic.mono hGA
  have ht := B.holomorphic.mono hGB
  have hg0 : ∀ q ∈ Z ∩ G, D.func q = 0 := fun q hq => D.vanishes q ⟨hq.1, hGD hq.2⟩
  have hs0 : ∀ q ∈ Z ∩ G, A.func q = 0 := fun q hq => A.vanishes q ⟨hq.1, hGA hq.2⟩
  have ht0 : ∀ q ∈ Z ∩ G, B.func q = 0 := fun q hq => B.vanishes q ⟨hq.1, hGB hq.2⟩
  have hgen : Ideal.span {Main.scalarPointGerm G hG D.func hg p hpG} =
      centerStalkIdeal 𝓘(ℂ, E) Z (p : X) := D.generates
  have hstart : conormalClassOfFunction Z G hG A.func hs hs0 p ⟨p.property, hpG⟩ =
      conormalClassOfFunction Z G hG B.func ht ht0 p ⟨p.property, hpG⟩ :=
    (A.represents p ⟨p.property, A.point_mem⟩).trans
      (heq.trans (B.represents p ⟨p.property, B.point_mem⟩).symm)
  obtain ⟨W, hW, hpW, hWG, hlocal⟩ := conormalClass_eq_on_neighborhood
    Z G hG D.func A.func B.func hg hs ht hg0 hs0 ht0 p ⟨p.property, hpG⟩ hgen hstart
  refine ⟨W, hW, hpW,
    (fun q hq => A.trace_subset q ⟨hq.1, hGA (hWG hq.2)⟩),
    (fun q hq => B.trace_subset q ⟨hq.1, hGB (hWG hq.2)⟩), ?_⟩
  intro q hq
  exact (A.represents q ⟨hq.1, hGA (hWG hq.2)⟩).symm.trans
    ((hlocal q hq).trans (B.represents q ⟨hq.1, hGB (hWG hq.2)⟩))

theorem stalkToPoint_injective (Z : Set X) (p : Z)
    (D : PrincipalEquationAt (E := E) Z p) :
    Function.Injective (stalkToPoint (E := E) Z p) := by
  apply TopCat.stalkToFiber_injective (representedLocal (E := E) Z) p
  intro U V fU hfU fV hfV heq
  let s : Section (E := E) Z U.val := ⟨fU, hfU⟩
  let t : Section (E := E) Z V.val := ⟨fV, hfV⟩
  obtain ⟨W, hW, hpW, hWU, hWV, hlocal⟩ :=
    s.eq_near_of_value_eq t p U.property V.property D heq
  let N : OpenNhds (X := TopCat.of Z) p := ⟨centerOpen Z W hW, hpW⟩
  have hNU : N ≤ U := fun q hq => hWU q ⟨q.property, hq⟩
  have hNV : N ≤ V := fun q hq => hWV q ⟨q.property, hq⟩
  exact ⟨N, homOfLE hNU, homOfLE hNV,
    fun q => hlocal q.val ⟨q.val.property, q.property⟩⟩

/-- The categorical sheaf stalk is identified with the actual quotient
I_p/I_p², not with the complex numerical value of a defining function. -/
def stalkEquiv (Z : Set X) (p : Z) (D : PrincipalEquationAt (E := E) Z p) :
    (sheaf (E := E) Z).presheaf.stalk p ≃ PointModule (E := E) Z p :=
  Equiv.ofBijective (stalkToPoint (E := E) Z p)
    ⟨stalkToPoint_injective Z p D, stalkToPoint_surjective Z p⟩

theorem stalkEquiv_germ (Z : Set X) (p : Z) (D : PrincipalEquationAt (E := E) Z p)
    (U : Opens Z) (hp : p ∈ U) (s : Section (E := E) Z U) :
    stalkEquiv Z p D ((sheaf (E := E) Z).presheaf.germ U p hp s) = s.val ⟨p, hp⟩ :=
  TopCat.stalkToFiber_germ (representedLocal (E := E) Z) U p hp s

end
end Ueda.Conormal
