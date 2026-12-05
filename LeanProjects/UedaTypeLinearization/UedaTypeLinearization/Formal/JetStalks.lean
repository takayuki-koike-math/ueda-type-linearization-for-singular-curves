module

public import UedaTypeLinearization.Formal.JetSheaf

/-! The categorical stalk of each actual infinitesimal quotient sheaf
is the ambient local ring modulo the corresponding ideal power. Local
principal equations imply propagation of equality; the stalk is not a
numerical fibre at the centre point. -/

@[expose] public section
open Set Filter TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

theorem exists_representative_of_jet (C : Set X) (n : ℕ) (p : C)
    (v : PointRing (E := E) C n p) :
    ∃ (V : Set X) (hV : IsOpen V) (hp : (p : X) ∈ V) (f : X → ℂ)
      (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f V),
      Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, E) C (p : X) ^ (n + 1))
        (Main.scalarPointGerm V hV f hf p hp) = v := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective v
  obtain ⟨f, hrep, hhol⟩ := a.property
  have hh : ∀ᶠ q in 𝓝 (p : X), ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ f q := by
    simpa only [nhdsSet_singleton] using hhol
  obtain ⟨V, hsub, hV, hpV⟩ := mem_nhds_iff.mp hh
  have hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f V := fun q hq => (hsub hq).contMDiffWithinAt
  refine ⟨V, hV, hpV, f, hf, ?_⟩
  rw [← ha]
  apply congrArg (Ideal.Quotient.mk _)
  exact Subtype.ext hrep

def stalkToPoint (C : Set X) (n : ℕ) (p : C) :
    (typeSheaf (E := E) C n).presheaf.stalk p → PointRing (E := E) C n p :=
  TopCat.stalkToFiber (localPredicate (E := E) C n) p

theorem stalkToPoint_surjective (C : Set X) (n : ℕ) (p : C) :
    Function.Surjective (stalkToPoint (E := E) C n p) := by
  apply TopCat.stalkToFiber_surjective
  intro v
  obtain ⟨V, hV, hp, f, hf, heq⟩ := exists_representative_of_jet C n p v
  let U := Conormal.centerOpen C V hV
  let A : Representative (E := E) C U := {
    domain := V
    isOpen := hV
    contains q := q.property
    func := f
    holomorphic := hf
  }
  exact ⟨⟨U, hp⟩, representativeValue A n, (representativeSection A n).property, heq⟩

theorem Section.eq_near_of_value_eq {C : Set X} {n : ℕ} {U V : Opens C}
    (s : Section (E := E) C n U) (t : Section (E := E) C n V)
    (p : C) (hpU : p ∈ U) (hpV : p ∈ V)
    (D : Conormal.PrincipalEquationAt (E := E) C p)
    (heq : s.val ⟨p, hpU⟩ = t.val ⟨p, hpV⟩) :
    ∃ (W : Set X) (hW : IsOpen W), (p : X) ∈ W ∧
      ∃ (hWU : ∀ q (hq : q ∈ C ∩ W), (⟨q, hq.1⟩ : C) ∈ U)
        (hWV : ∀ q (hq : q ∈ C ∩ W), (⟨q, hq.1⟩ : C) ∈ V),
        ∀ q (hq : q ∈ C ∩ W), s.val ⟨⟨q, hq.1⟩, hWU q hq⟩ =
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
  have hg0 : ∀ q ∈ C ∩ G, D.func q = 0 := fun q hq => D.vanishes q ⟨hq.1, hGD hq.2⟩
  have hgen : Ideal.span {Main.scalarPointGerm G hG D.func hg p hpG} =
      centerStalkIdeal 𝓘(ℂ, E) C (p : X) := D.generates
  have hstart : Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, E) C (p : X) ^ (n + 1))
      (Main.scalarPointGerm G hG A.func hs p hpG) =
      Ideal.Quotient.mk _ (Main.scalarPointGerm G hG B.func ht p hpG) :=
    (A.represents p ⟨p.property, A.point_mem⟩).trans
      (heq.trans (B.represents p ⟨p.property, B.point_mem⟩).symm)
  have hmem : Main.scalarPointGerm G hG (A.func - B.func) (hs.sub ht) p hpG ∈
      centerStalkIdeal 𝓘(ℂ, E) C (p : X) ^ (n + 1) := Ideal.Quotient.eq.mp hstart
  obtain ⟨W, hW, hpW, hWG, hlocal⟩ := center_power_holds_on_neighborhood
    C G hG D.func (A.func - B.func) hg (hs.sub ht) hg0 p hpG hgen (n + 1) hmem
  refine ⟨W, hW, hpW,
    (fun q hq => A.trace_subset q ⟨hq.1, hGA (hWG hq.2)⟩),
    (fun q hq => B.trace_subset q ⟨hq.1, hGB (hWG hq.2)⟩), ?_⟩
  intro q hq
  rw [← A.represents q ⟨hq.1, hGA (hWG hq.2)⟩,
    ← B.represents q ⟨hq.1, hGB (hWG hq.2)⟩]
  exact Ideal.Quotient.eq.mpr (hlocal q hq)

theorem stalkToPoint_injective (C : Set X) (n : ℕ) (p : C)
    (D : Conormal.PrincipalEquationAt (E := E) C p) :
    Function.Injective (stalkToPoint (E := E) C n p) := by
  apply TopCat.stalkToFiber_injective (localPredicate (E := E) C n) p
  intro U V fU hfU fV hfV heq
  let s : Section (E := E) C n U.val := ⟨fU, hfU⟩
  let t : Section (E := E) C n V.val := ⟨fV, hfV⟩
  obtain ⟨W, hW, hpW, hWU, hWV, hlocal⟩ :=
    s.eq_near_of_value_eq t p U.property V.property D heq
  let N : OpenNhds (X := TopCat.of C) p := ⟨Conormal.centerOpen C W hW, hpW⟩
  have hNU : N ≤ U := fun q hq => hWU q ⟨q.property, hq⟩
  have hNV : N ≤ V := fun q hq => hWV q ⟨q.property, hq⟩
  exact ⟨N, homOfLE hNU, homOfLE hNV, fun q => hlocal q.val ⟨q.val.property, q.property⟩⟩

def stalkEquiv (C : Set X) (n : ℕ) (p : C) (D : Conormal.PrincipalEquationAt (E := E) C p) :
    (typeSheaf (E := E) C n).presheaf.stalk p ≃ PointRing (E := E) C n p :=
  Equiv.ofBijective (stalkToPoint (E := E) C n p)
    ⟨stalkToPoint_injective C n p D, stalkToPoint_surjective C n p⟩

theorem stalkEquiv_germ (C : Set X) (n : ℕ) (p : C)
    (D : Conormal.PrincipalEquationAt (E := E) C p) (U : Opens C) (hp : p ∈ U)
    (s : Section (E := E) C n U) :
    stalkEquiv C n p D ((typeSheaf (E := E) C n).presheaf.germ U p hp s) = s.val ⟨p, hp⟩ :=
  TopCat.stalkToFiber_germ (localPredicate (E := E) C n) U p hp s

end
end Ueda.Formal
