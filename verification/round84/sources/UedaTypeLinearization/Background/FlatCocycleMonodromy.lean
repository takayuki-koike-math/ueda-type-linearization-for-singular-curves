module
public import UedaTypeLinearization.Background.FlatCocycleCovering

/-! Scalar monodromy of the actual covering associated to a cocycle.
Equivariance under fiber multiplication is proved using uniqueness of
path lifting, so the permutation action takes values in U(1) itself. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Topology Bundle
open scoped unitInterval
namespace Ueda.Coverings
noncomputable section
variable {E F X : Type} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace X]
  {p : E → X} {q : F → X}

theorem monodromy_natural (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (f : E → F) (hf : Continuous f) (hproj : q ∘ f = p)
    {x y : X} (γ : Path.Homotopic.Quotient x y) (e : p ⁻¹' {x}) :
    (hq.monodromy γ ⟨f e.val, (congrFun hproj e.val).trans e.property⟩).val =
      f (hp.monodromy γ e).val := by
  obtain ⟨γ⟩ := γ
  change (hq.monodromy (.mk γ) ⟨f e.val, (congrFun hproj e.val).trans e.property⟩).val =
    f (hp.liftPath γ e.val (γ.source.trans e.property.symm) 1)
  let Γ : C(I, F) := (⟨f, hf⟩ : C(E, F)).comp (hp.liftPath γ e.val (γ.source.trans e.property.symm))
  apply hq.monodromy_eq_apply_one (Γ := Γ)
  · funext s
    change q (f (hp.liftPath γ e.val (γ.source.trans e.property.symm) s)) = γ s
    exact (congrFun hproj _).trans
      (congrFun (hp.liftPath_lifts γ e.val (γ.source.trans e.property.symm)) s)
  · exact congrArg f (hp.liftPath_zero γ e.val (γ.source.trans e.property.symm))
end
end Ueda.Coverings

namespace Ueda.Flat
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {Z J : Type} [TopologicalSpace Z] (V : J → Set Z)
  (hV : ∀ j, IsOpen (V j)) (hc : ∀ x, ∃ j, x ∈ V j) (t : Cocycle V)

def Cocycle.rightTranslation (c : DiscreteCircle) :
    (t.coveringCore V hV hc).TotalSpace → (t.coveringCore V hV hc).TotalSpace :=
  fun p => ⟨p.proj, (show DiscreteCircle from p.snd) * c⟩

theorem Cocycle.rightTranslation_continuous (c : DiscreteCircle) :
    Continuous (t.rightTranslation V hV hc c) := by
  let K := t.coveringCore V hV hc
  apply continuous_iff_continuousAt.mpr
  intro p
  let T := K.localTrivAt p.proj
  have hp : p ∈ T.source := K.mk_mem_localTrivAt_source p.proj p.snd
  have hn : t.rightTranslation V hV hc c ⁻¹' T.source ∈ 𝓝 p := by
    change K.proj ⁻¹' V (K.indexAt p.proj) ∈ 𝓝 p
    exact ((hV _).preimage K.continuous_proj).mem_nhds (K.mem_baseSet_at _)
  apply (T.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left hn).mpr
  have hT := T.continuousAt hp
  have hconst : ContinuousAt (fun _ : K.TotalSpace => c) p := continuousAt_const
  have he : (T.toOpenPartialHomeomorph ∘ t.rightTranslation V hV hc c) =
      (fun e => ((T e).1, (T e).2 * c)) := by
    funext e
    exact Prod.ext rfl (t.discreteCoord_mul V _ _ _ (show DiscreteCircle from e.snd) c)
  rw [he]
  exact hT.fst.prodMk (hT.snd.mul hconst)

theorem Cocycle.fiber_eta {x : Z}
    (e : (t.coveringCore V hV hc).proj ⁻¹' {x}) :
    (⟨⟨x, e.val.snd⟩, rfl⟩ : (t.coveringCore V hV hc).proj ⁻¹' {x}) = e := by
  rcases e with ⟨⟨b, z⟩, hb⟩
  change b = x at hb
  subst b
  rfl

def Cocycle.transport {x y : Z} (γ : Path.Homotopic.Quotient x y)
    (a : DiscreteCircle) : DiscreteCircle :=
  ((t.coveringCore_isCoveringMap V hV hc).monodromy γ ⟨⟨x, a⟩, rfl⟩).val.snd

theorem Cocycle.transport_mul {x y : Z} (γ : Path.Homotopic.Quotient x y)
    (a c : DiscreteCircle) :
    t.transport V hV hc γ (a * c) = t.transport V hV hc γ a * c := by
  have h := Coverings.monodromy_natural (t.coveringCore_isCoveringMap V hV hc)
    (t.coveringCore_isCoveringMap V hV hc) (t.rightTranslation V hV hc c)
    (t.rightTranslation_continuous V hV hc c) rfl γ ⟨⟨x, a⟩, rfl⟩
  exact congrArg (fun e => (show DiscreteCircle from e.snd)) h

theorem Cocycle.transport_refl (x : Z) (a : DiscreteCircle) :
    t.transport V hV hc (.refl x) a = a := by
  have h := congrFun ((t.coveringCore_isCoveringMap V hV hc).monodromy_refl (x := x))
    (⟨⟨x, a⟩, rfl⟩ : (t.coveringCore V hV hc).proj ⁻¹' {x})
  exact congrArg (fun e => (show DiscreteCircle from e.val.snd)) h

theorem Cocycle.transport_trans {x y z : Z} (γ : Path.Homotopic.Quotient x y)
    (δ : Path.Homotopic.Quotient y z) (a : DiscreteCircle) :
    t.transport V hV hc (γ.trans δ) a = t.transport V hV hc δ (t.transport V hV hc γ a) := by
  let cov := t.coveringCore_isCoveringMap V hV hc
  change (cov.monodromy (γ.trans δ) ⟨⟨x, a⟩, rfl⟩).val.snd =
    (cov.monodromy δ ⟨⟨y, (cov.monodromy γ ⟨⟨x, a⟩, rfl⟩).val.snd⟩, rfl⟩).val.snd
  rw [cov.monodromy_trans_apply, t.fiber_eta V hV hc]

def Cocycle.discreteHolonomy (x : Z) : FundamentalGroup Z x →* DiscreteCircle where
  toFun γ := t.transport V hV hc γ.asHom 1
  map_one' := t.transport_refl V hV hc x 1
  map_mul' γ δ := by
    change t.transport V hV hc (δ.asHom.trans γ.asHom) 1 =
      t.transport V hV hc γ.asHom 1 * t.transport V hV hc δ.asHom 1
    rw [t.transport_trans V hV hc]
    simpa only [one_mul] using
      t.transport_mul V hV hc γ.asHom 1 (t.transport V hV hc δ.asHom 1)

/-- The concrete unitary character obtained by lifting actual paths. -/
def Cocycle.holonomy (x : Z) : FundamentalGroup Z x →* Circle :=
  discreteCircleEquiv.toMonoidHom.comp (t.discreteHolonomy V hV hc x)

end
end Ueda.Flat
