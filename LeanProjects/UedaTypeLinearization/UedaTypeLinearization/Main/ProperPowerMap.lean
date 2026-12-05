module

public import UedaTypeLinearization.Main.PowerGluing
public import UedaTypeLinearization.Main.ProperShrinking
public import UedaTypeLinearization.Main.HolomorphicOpen

/-!
# The forward proper-map construction for an actual power function

Source status: NOT COMPILED. All proof scripts still require Lean checking.

The new output is an actual proper, surjective map to the unit disc,
represented by a scalar function holomorphic on an open source, together
with its target-valued restriction. Its principal point ideal is I_Z^m.

The prepared-cover model does not itself encode that its ambient space is
locally compact or that its centre is a nonempty hypersurface with empty
interior. These three hypotheses are explicit below. Neither a proper map,
a local open-mapping conclusion, nor existence of a disc in the image is
assumed. The curve-to-prepared-cover construction, the converse local-root
and frame comparison, and a general analytic-divisor API are not supplied
by this module.
-/

open scoped Topology Manifold ContDiff
open Set Filter Metric

namespace Ueda.Main

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Multiplication by an explicitly invertible scalar does not change a
principal ideal. This small algebra lemma avoids any divisor abstraction. -/
public theorem span_singleton_mul_of_left_inverse
    {R : Type*} [CommRing R] (c d a : R) (hdc : d * c = 1) :
    Ideal.span ({c * a} : Set R) = Ideal.span ({a} : Set R) := by
  have hc : IsUnit c :=
    ⟨⟨c, d, (mul_comm c d).trans hdc, hdc⟩, rfl⟩
  exact Ideal.span_singleton_mul_left_unit hc a

section ConstantGerms

variable {E X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

/-- Constant complex functions as actual holomorphic point germs. This is
a ring map, so a nonzero complex constant has an explicit germ inverse. -/
@[expose] public def constantPointGermHom (p : X) :
    ℂ →+* HolomorphicAlong 𝓘(ℂ, E) ({p} : Set X) where
  toFun c := HolomorphicAlong.ofFun 𝓘(ℂ, E) (fun _ => c)
    (Filter.Eventually.of_forall (fun _ => contMDiffAt_const))
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] public theorem constantPointGermHom_val (p : X) (c : ℂ) :
    (constantPointGermHom (E := E) p c).val =
      ((fun _ : X => c) : Germ (𝓝ˢ ({p} : Set X)) ℂ) := rfl

end ConstantGerms

variable {E X J : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [Fintype J]

/-- An output of the forward construction, not an input for linearization.
The power function retains the local defining equations; the restriction
retains the genuine topological properness and surjectivity witnesses. -/
public structure ProperPowerMap
    {P : PreparedCover E X J (Fin 1)} (L : LinearizedSystem P) (m : ℕ) where
  power : PowerFunction L m
  restriction : ProperDiscRestriction power.toFun (⋃ j, L.domain j) P.Z

/-- Ambient scalar representative of the unit-disc map. Only its values
on `restriction.domain` enter any holomorphic assertion. -/
@[expose] public def ProperPowerMap.toFun
    {P : PreparedCover E X J (Fin 1)} {L : LinearizedSystem P} {m : ℕ}
    (G : ProperPowerMap L m) : X → ℂ :=
  fun x => G.power.toFun x / (G.restriction.radius : ℂ)

/-- The unit-disc-valued map on the actual open source. -/
@[expose] public def ProperPowerMap.toMap
    {P : PreparedCover E X J (Fin 1)} {L : LinearizedSystem P} {m : ℕ}
    (G : ProperPowerMap L m) : G.restriction.domain → ball (0 : ℂ) 1 :=
  G.restriction.unitMap

@[simp] public theorem ProperPowerMap.toMap_val
    {P : PreparedCover E X J (Fin 1)} {L : LinearizedSystem P} {m : ℕ}
    (G : ProperPowerMap L m) (x : G.restriction.domain) :
    (G.toMap x : ℂ) = G.toFun x := rfl

public theorem ProperPowerMap.proper
    {P : PreparedCover E X J (Fin 1)} {L : LinearizedSystem P} {m : ℕ}
    (G : ProperPowerMap L m) : IsProperMap G.toMap :=
  G.restriction.unitMap_proper

public theorem ProperPowerMap.surjective
    {P : PreparedCover E X J (Fin 1)} {L : LinearizedSystem P} {m : ℕ}
    (G : ProperPowerMap L m) : Function.Surjective G.toMap :=
  G.restriction.unitMap_surjective

public theorem ProperPowerMap.holomorphic
    {P : PreparedCover E X J (Fin 1)} {L : LinearizedSystem P} {m : ℕ}
    (G : ProperPowerMap L m) :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ G.toFun G.restriction.domain := by
  have hmul : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞
      (G.power.toFun * (fun _ : X => (G.restriction.radius : ℂ)⁻¹))
      G.restriction.domain :=
    (G.power.holomorphic.mono G.restriction.subordinate).mul
      (contMDiffOn_const (c := (G.restriction.radius : ℂ)⁻¹))
  apply hmul.congr
  intro x _hx
  change G.power.toFun x / (G.restriction.radius : ℂ) =
    G.power.toFun x * (G.restriction.radius : ℂ)⁻¹
  exact div_eq_mul_inv _ _

public theorem ProperPowerMap.zero_iff
    {P : PreparedCover E X J (Fin 1)} {L : LinearizedSystem P} {m : ℕ}
    (G : ProperPowerMap L m) (x : X) (hx : x ∈ G.restriction.domain) :
    G.toFun x = 0 ↔ x ∈ P.Z := by
  have hr : (G.restriction.radius : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt G.restriction.radius_pos)
  simpa only [ProperPowerMap.toFun, div_eq_zero_iff, hr, or_false] using
    G.power.zero_iff x (G.restriction.subordinate hx)

/-- The rescaled local equation records the nonzero constant explicitly,
rather than confusing a zero-set equality with multiplicity. -/
public theorem ProperPowerMap.local_eq
    {P : PreparedCover E X J (Fin 1)} {L : LinearizedSystem P} {m : ℕ}
    (G : ProperPowerMap L m) (j : J) (x : X)
    (hx : x ∈ G.restriction.domain ∩ L.domain j) :
    G.toFun x = (G.restriction.radius : ℂ)⁻¹ * L.scalar j x ^ m := by
  simp only [ProperPowerMap.toFun, G.power.local_eq j x hx.2,
    div_eq_mul_inv, mul_comm]

/-- The actual point germ of the rescaled map is the original point germ
times the inverse radius. Different representatives and open domains
are handled through the inherited function-germ ring. -/
public theorem ProperPowerMap.pointGerm_eq_scaled
    {P : PreparedCover E X J (Fin 1)} {L : LinearizedSystem P} {m : ℕ}
    (G : ProperPowerMap L m) (p : X) (hp : p ∈ G.restriction.domain) :
    scalarPointGerm G.restriction.domain G.restriction.isOpen
        G.toFun G.holomorphic p hp =
      constantPointGermHom (E := E) p (G.restriction.radius : ℂ)⁻¹ *
        scalarPointGerm (⋃ j, L.domain j) (isOpen_iUnion L.isOpen)
          G.power.toFun G.power.holomorphic p (G.restriction.subordinate hp) := by
  apply Subtype.ext
  change (Germ.coeRingHom (R := ℂ) (𝓝ˢ ({p} : Set X))) G.toFun =
    (Germ.coeRingHom (R := ℂ) (𝓝ˢ ({p} : Set X)))
        (fun _ : X => (G.restriction.radius : ℂ)⁻¹) *
      (Germ.coeRingHom (R := ℂ) (𝓝ˢ ({p} : Set X))) G.power.toFun
  rw [← map_mul]
  apply congrArg (Germ.coeRingHom (R := ℂ) (𝓝ˢ ({p} : Set X)))
  funext x
  simp only [ProperPowerMap.toFun, Pi.mul_apply, div_eq_mul_inv, mul_comm]

/-- Multiplicity survives both shrinking and rescaling: the principal
ideal of the resulting unit-disc map at every centre point is I_Z^m.
This is an equality in the actual holomorphic point ring, not a new
abstract predicate called "divisor". -/
public theorem ProperPowerMap.principalIdeal_eq_center_pow
    {P : PreparedCover E X J (Fin 1)} {L : LinearizedSystem P} {m : ℕ}
    (G : ProperPowerMap L m) (p : X) (hp : p ∈ P.Z) :
    Ideal.span {(scalarPointGerm G.restriction.domain G.restriction.isOpen
        G.toFun G.holomorphic p (G.restriction.contains hp))} =
      centerStalkIdeal 𝓘(ℂ, E) P.Z p ^ m := by
  have hr : (G.restriction.radius : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt G.restriction.radius_pos)
  let c := constantPointGermHom (E := E) p (G.restriction.radius : ℂ)⁻¹
  let d := constantPointGermHom (E := E) p (G.restriction.radius : ℂ)
  have hdc : d * c = 1 := by
    dsimp [d, c]
    rw [← map_mul, mul_inv_cancel₀ hr, map_one]
  rw [G.pointGerm_eq_scaled p (G.restriction.contains hp)]
  rw [span_singleton_mul_of_left_inverse c d _ hdc]
  obtain ⟨j, hpj⟩ := mem_iUnion.mp (L.covers hp)
  exact G.power.principalIdeal_eq_center_pow j p ⟨hp, hpj⟩

/-- Forward construction of the proper unit-disc map from a power
function. The analytic image-neighbourhood lemma discharges the sole
local image hypothesis of the topological shrinking theorem. -/
public theorem PowerFunction.exists_properPowerMap
    [LocallyCompactSpace X]
    {P : PreparedCover E X J (Fin 1)} {L : LinearizedSystem P} {m : ℕ}
    (F : PowerFunction L m) (hne : P.Z.Nonempty) (hthin : interior P.Z = ∅) :
    Nonempty (ProperPowerMap L m) := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨D⟩ := exists_properDiscRestriction_of_image_nhds
    F.toFun (⋃ j, L.domain j) P.Z (isOpen_iUnion L.isOpen)
    F.holomorphic.continuousOn P.hZ L.covers F.zero_iff (by
      intro W hW hZW hWΩ
      exact holomorphic_image_mem_nhds_zero F.toFun (⋃ j, L.domain j) P.Z
        (isOpen_iUnion L.isOpen) F.holomorphic F.zero_iff hthin
        p (L.covers hp) hp W hW (hZW hp) hWΩ)
  exact ⟨⟨F, D⟩⟩

end

end Ueda.Main
