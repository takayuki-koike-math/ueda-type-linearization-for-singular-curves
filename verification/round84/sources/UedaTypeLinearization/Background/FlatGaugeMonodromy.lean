module
public import UedaTypeLinearization.Background.FlatSimplyConnectedTriviality
public import UedaTypeLinearization.Background.SimplicialFlatCochains

/-! A zero simplicial period gives an actual flat gauge, a continuous
section of the associated covering, and trivial path-lifting monodromy.
This explicitly connects the homological gauge test to actual paths. -/
@[expose] public section
open Set Topology Bundle
open scoped unitInterval
namespace Ueda.Flat
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {Z J : Type} [TopologicalSpace Z] (V : J → Set Z)
  (hV : ∀ j, IsOpen (V j)) (hc : ∀ x, ∃ j, x ∈ V j) (t : Cocycle V)

def gaugeValue (u : Cochain V) (i : J) (x : Z) : DiscreteCircle := by
  classical
  exact if h : x ∈ V i then (show DiscreteCircle from u i ⟨x,h⟩) else 1

theorem gaugeValue_on (u : Cochain V) (i : J) (x : Z) (hx : x ∈ V i) :
    gaugeValue V u i x = u i ⟨x,hx⟩ := by
  classical
  exact dif_pos hx

theorem gaugeValue_continuousOn (u : Cochain V) (i : J) :
    ContinuousOn (gaugeValue V u i) (V i) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : IsLocallyConstant (fun x : V i => (show DiscreteCircle from u i x)) :=
    (u i).isLocallyConstant
  convert (IsLocallyConstant.iff_continuous _).mp h using 1
  funext x
  exact gaugeValue_on V u i x.val x.property

def Cocycle.gaugeSectionFun (u : Cochain V) : Z → (t.coveringCore V hV hc).TotalSpace :=
  fun x => ⟨x,(show DiscreteCircle from u ((hc x).choose) ⟨x,(hc x).choose_spec⟩)⟩

theorem Cocycle.gaugeSection_chart (u : Cochain V) (hu : coboundary V u = t)
    (i : J) (x : Z) (hx : x ∈ V i) :
    (t.coveringCore V hV hc).localTriv i (t.gaugeSectionFun V hV hc u x) =
      (x,gaugeValue V u i x) := by
  apply Prod.ext
  · rfl
  change t.discreteCoord V ((hc x).choose) i x
    (show DiscreteCircle from u ((hc x).choose) ⟨x,(hc x).choose_spec⟩) =
    gaugeValue V u i x
  rw [t.discreteCoord_on V _ i x (hc x).choose_spec hx, gaugeValue_on V u i x hx]
  have hh := congrArg (fun s : Cocycle V => s.val i ((hc x).choose)
    ⟨x,hx,(hc x).choose_spec⟩) hu
  change u i ⟨x,hx⟩ / u ((hc x).choose) ⟨x,(hc x).choose_spec⟩ = _ at hh
  change t.val i ((hc x).choose) _ * u ((hc x).choose) _ = u i _
  rw [← hh,div_mul_cancel]

theorem Cocycle.gaugeSection_continuous (u : Cochain V) (hu : coboundary V u = t) :
    Continuous (t.gaugeSectionFun V hV hc u) := by
  let K := t.coveringCore V hV hc
  apply continuous_iff_continuousAt.mpr
  intro x
  let i := (hc x).choose
  have hx : x ∈ V i := (hc x).choose_spec
  let T := K.localTriv i
  have hn : t.gaugeSectionFun V hV hc u ⁻¹' T.source ∈ 𝓝 x := (hV i).mem_nhds hx
  apply (T.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left hn).mpr
  have he : (T.toOpenPartialHomeomorph ∘ t.gaugeSectionFun V hV hc u) =ᶠ[𝓝 x]
      (fun y => (y,gaugeValue V u i y)) := by
    filter_upwards [(hV i).mem_nhds hx] with y hy
    exact t.gaugeSection_chart V hV hc u hu i y hy
  apply (continuousAt_congr he).mpr
  exact continuousAt_id.prodMk
    ((gaugeValue_continuousOn V u i).continuousAt ((hV i).mem_nhds hx))

def Cocycle.gaugeSection (u : Cochain V) (hu : coboundary V u = t) :
    C(Z,(t.coveringCore V hV hc).TotalSpace) :=
  ⟨t.gaugeSectionFun V hV hc u,t.gaugeSection_continuous V hV hc u hu⟩

theorem Cocycle.transport_of_section
    (s : C(Z,(t.coveringCore V hV hc).TotalSpace))
    (hs : (t.coveringCore V hV hc).proj ∘ s = id)
    {x y : Z} (γ : Path.Homotopic.Quotient x y) :
    t.transport V hV hc γ (show DiscreteCircle from (s x).snd) =
      (show DiscreteCircle from (s y).snd) := by
  obtain ⟨γ⟩ := γ
  let cov := t.coveringCore_isCoveringMap V hV hc
  let Γ : C(I,(t.coveringCore V hV hc).TotalSpace) := s.comp γ.toContinuousMap
  have hΓ : (t.coveringCore V hV hc).proj ∘ Γ = γ := by
    funext r
    exact congrFun hs (γ r)
  have hΓ0 : Γ 0 = ⟨x,(s x).snd⟩ := by
    change s (γ 0) = _
    rw [γ.source]
    exact (congrArg Subtype.val (t.fiber_eta V hV hc
      ⟨s x,congrFun hs x⟩)).symm
  have hh := cov.monodromy_eq_apply_one
    (e := ⟨⟨x,(s x).snd⟩,rfl⟩) (Γ := Γ) hΓ hΓ0
  have hz := congrArg (fun e => (show DiscreteCircle from e.snd)) hh
  have hΓ1 : Γ 1 = s y := by
    change s (γ 1) = s y
    rw [γ.target]
  change t.transport V hV hc (.mk γ) (show DiscreteCircle from (s x).snd) =
    (show DiscreteCircle from (Γ 1).snd) at hz
  rw [hΓ1] at hz
  exact hz

theorem Cocycle.holonomy_eq_one_of_gauge (u : Cochain V) (hu : coboundary V u = t)
    (x : Z) : t.holonomy V hV hc x = 1 := by
  apply MonoidHom.ext
  intro γ
  let s := t.gaugeSection V hV hc u hu
  have hs : (t.coveringCore V hV hc).proj ∘ s = id := rfl
  let a : DiscreteCircle := (s x).snd
  have hh : t.transport V hV hc γ.asHom 1 * a = a := by
    rw [← t.transport_mul V hV hc γ.asHom 1 a,one_mul]
    exact t.transport_of_section V hV hc s hs γ.asHom
  have he := mul_right_cancel (hh.trans (one_mul a).symm)
  exact he

end
end Ueda.Flat

namespace Ueda.Simplicial
noncomputable section
variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n))

theorem flatPeriods_zero_implies_pathHolonomy_trivial (t : Flat.Cocycle (star K))
    (ht : flatPeriods K t = 0) (x : Realization K) :
    t.holonomy (star K) (star_isOpen K) (stars_cover K) x = 1 := by
  obtain ⟨u,hu⟩ := flatPeriods_zero_implies_gauge K t ht
  exact t.holonomy_eq_one_of_gauge _ _ _ u hu x
end
end Ueda.Simplicial
