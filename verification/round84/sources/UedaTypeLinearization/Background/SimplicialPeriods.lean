module
public import UedaTypeLinearization.Background.FiniteSimplicialHomology
public import UedaTypeLinearization.Background.CircleCharacterExtension

/-! Evaluation of closed one-cochains on actual cycles modulo boundaries.
The zero-period criterion is proved by extension of characters, so no
cohomology comparison or gauge criterion is a premise. -/
@[expose] public section
namespace Ueda.Simplicial
noncomputable section
variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
  {A : Type} [AddCommGroup A]

def periods (f : OneChains K →ₗ[ℤ] A)
    (hf : f.comp (boundaryTwo K) = 0) : H1 K →ₗ[ℤ] A :=
  (Boundaries K).liftQ (f.comp (Cycles K).subtype) (by
    rintro z ⟨c, rfl⟩
    change f (boundaryTwo K c) = 0
    exact DFunLike.congr_fun hf c)

@[simp] theorem periods_mk (f : OneChains K →ₗ[ℤ] A)
    (hf : f.comp (boundaryTwo K) = 0) (c : Cycles K) :
    periods K f hf (Submodule.Quotient.mk c) = f c.val := rfl

theorem periods_zero_iff [Module.Injective ℤ A] (f : OneChains K →ₗ[ℤ] A)
    (hf : f.comp (boundaryTwo K) = 0) :
    periods K f hf = 0 ↔ ∃ g : ZeroChains (n := n) →ₗ[ℤ] A,
      g.comp (boundaryOne K) = f := by
  constructor
  · intro h
    apply Characters.extend_from_kernel (boundaryOne K) f
    intro c hc
    exact DFunLike.congr_fun h (Submodule.Quotient.mk ⟨c, hc⟩)
  · rintro ⟨g, rfl⟩
    apply LinearMap.ext
    intro q
    obtain ⟨c, rfl⟩ := (Boundaries K).mkQ_surjective q
    change g (boundaryOne K c.val) = 0
    rw [c.property, map_zero]

end
end Ueda.Simplicial
