module

public import UedaTypeLinearization.Main.ProperPowerMap

/-! Torsion of a class gives t_jk^m = a_j/a_k, not t_jk^m = 1.
The functions u_j^m/a_j glue without changing the prescribed first-order
frames. Their multiplicity is verified in the actual holomorphic point
rings, and the proper unit-disc restriction is constructed. -/

@[expose] public section
open Set Filter Metric
open scoped Topology Manifold ContDiff
namespace Ueda.Main
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {E X J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [Fintype J]

structure WeightedPowerFunction
    {P : PreparedCover E X J (Fin 1)} (L : LinearizedSystem P) (m : ℕ) (a : J → ℂ) where
  toFun : X → ℂ
  holomorphic : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ toFun (⋃ j, L.domain j)
  local_eq : ∀ j x, x ∈ L.domain j → toFun x = (a j)⁻¹ * L.scalar j x ^ m
  zero_iff : ∀ x, x ∈ ⋃ j, L.domain j → (toFun x = 0 ↔ x ∈ P.Z)

theorem LinearizedSystem.exists_weightedPowerFunction
    {P : PreparedCover E X J (Fin 1)} (L : LinearizedSystem P)
    (m : ℕ) (hm : 0 < m) (a : J → ℂ) (ha : ∀ j, a j ≠ 0)
    (hpower : ∀ j k x, x ∈ L.domain j ∩ L.domain k →
      L.transition j k x 0 0 ^ m = a j / a k) :
    Nonempty (WeightedPowerFunction L m a) := by
  have hglue : ∀ j k x, x ∈ L.domain j ∩ L.domain k →
      (a j)⁻¹ * L.scalar j x ^ m = (a k)⁻¹ * L.scalar k x ^ m := by
    intro j k x hx
    rw [L.scalar_equation j k x hx, mul_pow, hpower j k x hx]
    field_simp [ha j, ha k]
  obtain ⟨f, hf⟩ := exists_glued_scalar_function L.domain
    (fun j x => (a j)⁻¹ * L.scalar j x ^ m) hglue
  have hhol : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f (⋃ j, L.domain j) :=
    contMDiffOn_of_local_scalar_equalities L.domain L.isOpen _
      (fun j => contMDiffOn_const.mul ((L.scalar_holomorphic j).pow m)) f hf
  refine ⟨⟨f, hhol, hf, ?_⟩⟩
  intro x hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  rw [hf j x hj, mul_eq_zero, inv_eq_zero, or_iff_right (ha j),
    pow_eq_zero_iff (Nat.ne_of_gt hm)]
  exact L.scalar_zero_iff j x hj

theorem LinearizedSystem.weightedPower_after_shrinking
    {P : PreparedCover E X J (Fin 1)} (L : LinearizedSystem P)
    (m : ℕ) (hm : 0 < m) (a : J → ℂ) (ha : ∀ j, a j ≠ 0)
    (hpower : ∀ j k (p : StalkOverlapPoints P.Z P.V j k),
      P.T j k p 0 0 ^ m = a j / a k) :
    ∃ L' : LinearizedSystem P, Nonempty (WeightedPowerFunction L' m a) := by
  obtain ⟨L', hL'⟩ := L.ensure_transition_property
    (fun j k t => t 0 0 ^ m = a j / a k) hpower
  exact ⟨L', L'.exists_weightedPowerFunction m hm a ha hL'⟩

theorem WeightedPowerFunction.pointGerm_eq_weighted
    {P : PreparedCover E X J (Fin 1)} {L : LinearizedSystem P} {m : ℕ} {a : J → ℂ}
    (F : WeightedPowerFunction L m a) (j : J) (p : X) (hp : p ∈ L.domain j) :
    scalarPointGerm (⋃ k, L.domain k) (isOpen_iUnion L.isOpen)
      F.toFun F.holomorphic p (mem_iUnion.mpr ⟨j, hp⟩) =
      constantPointGermHom (E := E) p (a j)⁻¹ *
        manifoldPointCoordinates (L.domain j) (L.isOpen j) (L.coord j)
          (L.holomorphic j) p hp 0 ^ m := by
  apply Subtype.ext
  change (F.toFun : Germ (𝓝ˢ ({p} : Set X)) ℂ) =
    ((fun _ : X => (a j)⁻¹) : Germ (𝓝ˢ ({p} : Set X)) ℂ) *
      (manifoldPointCoordinates (L.domain j) (L.isOpen j) (L.coord j)
        (L.holomorphic j) p hp 0).val ^ m
  rw [manifoldPointCoordinates_val]
  change (Germ.coeRingHom (R := ℂ) (𝓝ˢ ({p} : Set X))) F.toFun =
    (Germ.coeRingHom (R := ℂ) (𝓝ˢ ({p} : Set X))) (fun _ : X => (a j)⁻¹) *
      ((Germ.coeRingHom (R := ℂ) (𝓝ˢ ({p} : Set X))) (fun x => L.coord j x 0)) ^ m
  rw [← map_pow, ← map_mul]
  apply Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  filter_upwards [(L.isOpen j).mem_nhds hp] with x hx
  exact F.local_eq j x hx

theorem WeightedPowerFunction.principalIdeal_eq_center_pow
    {P : PreparedCover E X J (Fin 1)} {L : LinearizedSystem P} {m : ℕ} {a : J → ℂ}
    (F : WeightedPowerFunction L m a) (ha : ∀ j, a j ≠ 0)
    (j : J) (p : X) (hp : p ∈ P.Z ∩ L.domain j) :
    Ideal.span {(scalarPointGerm (⋃ k, L.domain k) (isOpen_iUnion L.isOpen)
      F.toFun F.holomorphic p (mem_iUnion.mpr ⟨j, hp.2⟩))} =
        centerStalkIdeal 𝓘(ℂ, E) P.Z p ^ m := by
  let u := manifoldPointCoordinates (L.domain j) (L.isOpen j) (L.coord j)
    (L.holomorphic j) p hp.2
  have hrange : Set.range u = {u 0} := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      simp only [hi, mem_singleton_iff]
    · intro hz
      exact ⟨0, (mem_singleton_iff.mp hz).symm⟩
  have hgen : Ideal.span {u 0} = centerStalkIdeal 𝓘(ℂ, E) P.Z p := by
    rw [← hrange]
    exact (L.frame j p hp).1
  rw [F.pointGerm_eq_weighted j p hp.2]
  rw [span_singleton_mul_of_left_inverse _ (constantPointGermHom (E := E) p (a j)) _
    (by rw [← map_mul, mul_inv_cancel₀ (ha j), map_one])]
  rw [← Ideal.span_singleton_pow]
  exact congrArg (fun I => I ^ m) hgen

/-- A concrete representative of the effective Cartier-divisor condition:
all point ideals equal I_C^m, in addition to the zero-set equality. -/
structure DivisorFunction (E X : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
    (C : Set X) (m : ℕ) where
  domain : Set X
  isOpen : IsOpen domain
  contains : C ⊆ domain
  toFun : X → ℂ
  holomorphic : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ toFun domain
  zero_iff : ∀ x, x ∈ domain → (toFun x = 0 ↔ x ∈ C)
  multiplicity : ∀ p (hp : p ∈ C),
    Ideal.span {scalarPointGerm domain isOpen toFun holomorphic p (contains hp)} =
      centerStalkIdeal 𝓘(ℂ, E) C p ^ m

structure DivisorDiscMap (E X : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
    (C : Set X) (m : ℕ) extends DivisorFunction E X C m where
  mem_disc : ∀ x ∈ domain, toFun x ∈ ball (0 : ℂ) 1
  proper : IsProperMap (fun x : domain => (⟨toFun x, mem_disc x x.property⟩ : ball (0 : ℂ) 1))
  surjective : Function.Surjective
    (fun x : domain => (⟨toFun x, mem_disc x x.property⟩ : ball (0 : ℂ) 1))

def DivisorDiscMap.toMap {C : Set X} {m : ℕ} (F : DivisorDiscMap E X C m) :
    F.domain → ball (0 : ℂ) 1 := fun x => ⟨F.toFun x, F.mem_disc x x.property⟩

theorem DivisorDiscMap.center_nonempty {C : Set X} {m : ℕ} (F : DivisorDiscMap E X C m) :
    C.Nonempty := by
  obtain ⟨x, hx⟩ := F.surjective ⟨0, by simp⟩
  exact ⟨x.val, (F.zero_iff x x.property).mp (congrArg Subtype.val hx)⟩

def WeightedPowerFunction.toDivisorFunction
    {P : PreparedCover E X J (Fin 1)} {L : LinearizedSystem P} {m : ℕ} {a : J → ℂ}
    (F : WeightedPowerFunction L m a) (ha : ∀ j, a j ≠ 0) : DivisorFunction E X P.Z m where
  domain := ⋃ j, L.domain j
  isOpen := isOpen_iUnion L.isOpen
  contains := L.covers
  toFun := F.toFun
  holomorphic := F.holomorphic
  zero_iff := F.zero_iff
  multiplicity p hp := by
    obtain ⟨j, hj⟩ := mem_iUnion.mp (L.covers hp)
    exact F.principalIdeal_eq_center_pow ha j p ⟨hp, hj⟩

theorem DivisorFunction.exists_properDiscMap [LocallyCompactSpace X]
    {C : Set X} {m : ℕ} (F : DivisorFunction E X C m)
    (hcompact : IsCompact C) (hne : C.Nonempty) (hthin : interior C = ∅) :
    Nonempty (DivisorDiscMap E X C m) := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨D⟩ := exists_properDiscRestriction_of_image_nhds F.toFun F.domain C F.isOpen
    F.holomorphic.continuousOn hcompact F.contains F.zero_iff (by
      intro W hW hCW hWF
      exact holomorphic_image_mem_nhds_zero F.toFun F.domain C F.isOpen F.holomorphic
        F.zero_iff hthin p (F.contains hp) hp W hW (hCW hp) hWF)
  let f : X → ℂ := fun x => F.toFun x / (D.radius : ℂ)
  have hr : (D.radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt D.radius_pos)
  have hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f D.domain := by
    apply ((F.holomorphic.mono D.subordinate).mul
      (contMDiffOn_const (c := (D.radius : ℂ)⁻¹))).congr
    intro x _
    exact div_eq_mul_inv _ _
  have hpoint (q : X) (hq : q ∈ C) :
      scalarPointGerm D.domain D.isOpen f hf q (D.contains hq) =
        constantPointGermHom (E := E) q (D.radius : ℂ)⁻¹ *
          scalarPointGerm F.domain F.isOpen F.toFun F.holomorphic q (F.contains hq) := by
    apply Subtype.ext
    change (f : Germ (𝓝ˢ ({q} : Set X)) ℂ) =
      ((fun _ : X => (D.radius : ℂ)⁻¹) : Germ (𝓝ˢ ({q} : Set X)) ℂ) *
        (F.toFun : Germ (𝓝ˢ ({q} : Set X)) ℂ)
    apply Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall (fun x => by simp only [f, div_eq_mul_inv, mul_comm])
  refine ⟨{
    domain := D.domain
    isOpen := D.isOpen
    contains := D.contains
    toFun := f
    holomorphic := hf
    zero_iff := ?_
    multiplicity := ?_
    mem_disc := fun x hx => (D.unitMap ⟨x, hx⟩).property
    proper := D.unitMap_proper
    surjective := D.unitMap_surjective
  }⟩
  · intro x hx
    simpa only [f, div_eq_zero_iff, hr, or_false] using F.zero_iff x (D.subordinate hx)
  · intro q hq
    rw [hpoint q hq]
    rw [span_singleton_mul_of_left_inverse _ (constantPointGermHom (E := E) q (D.radius : ℂ)) _
      (by rw [← map_mul, mul_inv_cancel₀ hr, map_one])]
    exact F.multiplicity q hq

theorem LinearizedSystem.exists_divisorDiscMap_of_center_gauge [LocallyCompactSpace X]
    {P : PreparedCover E X J (Fin 1)} (L : LinearizedSystem P)
    (hne : P.Z.Nonempty) (hthin : interior P.Z = ∅)
    (m : ℕ) (hm : 0 < m) (a : J → ℂ) (ha : ∀ j, a j ≠ 0)
    (hpower : ∀ j k (p : StalkOverlapPoints P.Z P.V j k),
      P.T j k p 0 0 ^ m = a j / a k) :
    Nonempty (DivisorDiscMap E X P.Z m) := by
  obtain ⟨L', ⟨F⟩⟩ := L.weightedPower_after_shrinking m hm a ha hpower
  exact (F.toDivisorFunction ha).exists_properDiscMap P.hZ hne hthin

end
end Ueda.Main
