module

public import UedaTypeLinearization.Formal.Completion

/-! Formal comparisons use units in the actual compatible inverse-limit
ring. The overlap equation is imposed at every order, with the original
point-dependent transition and first-order frame normalization. -/

@[expose] public section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
variable {X J R : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1))

def TransitionEquations (domain : R → Set X) (hW : ∀ r, IsOpen (domain r))
    (source : R → J) (subordinate : ∀ r, domain r ⊆ P.V (source r))
    (coefficient : ∀ r, (Completion (E := ℂ × ℂ) P.Z
      (Conormal.centerOpen P.Z (domain r) (hW r)))ˣ) : Prop :=
  ∀ (n : ℕ) (r s : R) (p : StalkOverlapPoints P.Z domain r s),
    let q : StalkOverlapPoints P.Z P.V (source r) (source s) :=
      refinedStalkPoint P.Z P.V domain source subordinate r s p
    let mk := Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) P.Z (p : X) ^ (n + 1))
    let ar := unitJetAt (coefficient r) n ⟨⟨p.val, p.property.1⟩, p.property.2.1⟩
    let as' := unitJetAt (coefficient s) n ⟨⟨p.val, p.property.1⟩, p.property.2.2⟩
    ar * mk (P.initialScalarGerm (source r) p q.property.2.1) =
      mk (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X)
        (P.T (source r) (source s) q 0 0)) *
      (as' * mk (P.initialScalarGerm (source s) p q.property.2.2))

structure RefinedSystem (R : Type) where
  domain : R → Set X
  isOpen : ∀ r, IsOpen (domain r)
  source : R → J
  subordinate : ∀ r, domain r ⊆ P.V (source r)
  covers : P.Z ⊆ ⋃ r, domain r
  coefficient : ∀ r, (Completion (E := ℂ × ℂ) P.Z
    (Conormal.centerOpen P.Z (domain r) (isOpen r)))ˣ
  normalized : ∀ r, project (E := ℂ × ℂ) P.Z
    (Conormal.centerOpen P.Z (domain r) (isOpen r)) 0 (coefficient r).val = 1
  equation : TransitionEquations P domain isOpen source subordinate coefficient

def HasFormalComparison : Prop := ∃ R : Type, Nonempty (RefinedSystem P R)

end
end Ueda.Formal
