module
public import UedaTypeLinearization.Oka.PreparedPlaneRelations

/-! Elementary transport of actual centred plane germs. -/
@[expose] public section
open Set Filter Polynomial
open scoped Topology BigOperators Classical
namespace Ueda.Oka
noncomputable section
open Extension
set_option backward.isDefEq.respectTransparency false

@[simp] theorem planeGermAt_value (f : ℂ × ℂ → ℂ) (p : ℂ × ℂ) (hf : AnalyticAt ℂ f p) :
    AnalyticPlaneGerm.value (planeGermAt f p hf) = f p := by
  change f (0 + p) = f p
  rw [zero_add]

theorem planeGermAt_congr {f g : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (he : f =ᶠ[𝓝 p] g) :
    planeGermAt f p hf = planeGermAt g p hg := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact he.comp_tendsto (by simpa only [id_eq, zero_add] using
    (continuousAt_id.add_const p).tendsto (x := (0 : ℂ × ℂ)))

@[simp] theorem planeGermAt_mul (f g : ℂ × ℂ → ℂ) (p : ℂ × ℂ)
    (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) :
    planeGermAt (fun z => f z * g z) p (hf.mul hg) =
      planeGermAt f p hf * planeGermAt g p hg := rfl

@[simp] theorem planeGermAt_zero_center (f : ℂ × ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    planeGermAt f 0 hf = AnalyticPlaneGerm.ofFun f hf := by
  apply Subtype.ext
  simp only [planeGermAt, add_zero]

theorem planeGermAt_comp_linear (L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ))
    (f : ℂ × ℂ → ℂ) (p : ℂ × ℂ) (hf : AnalyticAt ℂ f (L p)) :
    planeGermAt (fun z => f (L z)) p (hf.comp_of_eq (L.analyticAt p) rfl) =
      AnalyticPlaneGerm.linearEquiv L (planeGermAt f (L p) hf) := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall (fun z => by simp only [map_add, Function.comp_def])

theorem planeGermAt_sum {ι : Type} [Fintype ι] (f : ι → ℂ × ℂ → ℂ) (p : ℂ × ℂ)
    (hf : ∀ i, AnalyticAt ℂ (f i) p) (hs : AnalyticAt ℂ (fun z => ∑ i, f i z) p) :
    planeGermAt (fun z => ∑ i, f i z) p hs = ∑ i, planeGermAt (f i) p (hf i) := by
  apply Subtype.ext
  rw [show (∑ i, planeGermAt (f i) p (hf i)).val = ∑ i, (planeGermAt (f i) p (hf i)).val from
    map_sum analyticPlaneSubring.subtype _ _]
  change Germ.coeRingHom (𝓝 (0 : ℂ × ℂ)) (fun z => ∑ i, f i (z + p)) =
    ∑ i, Germ.coeRingHom (𝓝 (0 : ℂ × ℂ)) (fun z => f i (z + p))
  have he : (fun z => ∑ i, f i (z + p)) = ∑ i, (fun z => f i (z + p)) := by
    funext z; simp only [Finset.sum_apply]
  rw [he, map_sum]

end
end Ueda.Oka
