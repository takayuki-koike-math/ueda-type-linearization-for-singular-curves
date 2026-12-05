module

public import UedaTypeLinearization.FiniteTransverseTaylor

/-! Actual associated-graded pieces of an ideal. The next power is a
submodule of the current power; no choice of a generator enters this
construction. Scalars descend from the ambient ring to its quotient. -/

@[expose] public section
open Set
namespace Ueda.Graded
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {R S : Type*} [CommRing R] [CommRing S]

def next (I : Ideal R) (q : ℕ) : Submodule R ↥(I ^ q) :=
  Submodule.comap (Submodule.subtype (I ^ q)) (I ^ (q + 1))

abbrev Piece (I : Ideal R) (q : ℕ) := ↥(I ^ q) ⧸ next I q

def mk (I : Ideal R) (q : ℕ) : ↥(I ^ q) →ₗ[R] Piece I q := (next I q).mkQ

@[simp] theorem mk_eq_zero (I : Ideal R) (q : ℕ) (f : ↥(I ^ q)) :
    mk I q f = 0 ↔ (f : R) ∈ I ^ (q + 1) :=
  Submodule.Quotient.mk_eq_zero _

theorem mk_eq_mk (I : Ideal R) (q : ℕ) (f g : ↥(I ^ q)) :
    mk I q f = mk I q g ↔ (f : R) - g ∈ I ^ (q + 1) :=
  Submodule.Quotient.eq _

theorem torsion (I : Ideal R) (q : ℕ) : Module.IsTorsionBySet R (Piece I q) I := by
  intro z a
  obtain ⟨f, rfl⟩ := (next I q).mkQ_surjective z
  rw [← map_smul]
  apply (mk_eq_zero I q _).mpr
  change (a : R) * (f : R) ∈ I ^ (q + 1)
  rw [pow_succ']
  exact Ideal.mul_mem_mul a.property f.property

instance reducedModule (I : Ideal R) (q : ℕ) : Module (R ⧸ I) (Piece I q) :=
  (torsion I q).module

@[simp] theorem quotient_smul (I : Ideal R) (q : ℕ) (a : R) (z : Piece I q) :
    Ideal.Quotient.mk I a • z = a • z := rfl

def powerMap (I : Ideal R) (J : Ideal S) (φ : R →+* S)
    (hφ : ∀ f ∈ I, φ f ∈ J) (q : ℕ) : ↥(I ^ q) →ₛₗ[φ] ↥(J ^ q) where
  toFun f := ⟨φ f, map_mem_ideal_pow φ I J (fun f hf => hφ f hf) q f.property⟩
  map_add' _ _ := Subtype.ext (φ.map_add _ _)
  map_smul' _ _ := Subtype.ext (φ.map_mul _ _)

def map (I : Ideal R) (J : Ideal S) (φ : R →+* S)
    (hφ : ∀ f ∈ I, φ f ∈ J) (q : ℕ) : Piece I q →ₛₗ[φ] Piece J q :=
  (next I q).mapQ (next J q) (powerMap I J φ hφ q) (by
    intro f hf
    exact map_mem_ideal_pow φ I J (fun f hf => hφ f hf) (q + 1) hf)

@[simp] theorem map_mk (I : Ideal R) (J : Ideal S) (φ : R →+* S)
    (hφ : ∀ f ∈ I, φ f ∈ J) (q : ℕ) (f : ↥(I ^ q)) :
    map I J φ hφ q (mk I q f) = mk J q (powerMap I J φ hφ q f) := rfl

theorem map_identity (I : Ideal R) (q : ℕ) (z : Piece I q) :
    map I I (RingHom.id R) (fun _ hf => hf) q z = z := by
  obtain ⟨f, rfl⟩ := (next I q).mkQ_surjective z
  rfl

theorem map_composition {T : Type*} [CommRing T]
    (I : Ideal R) (J : Ideal S) (K : Ideal T) (φ : R →+* S) (ψ : S →+* T)
    (hφ : ∀ f ∈ I, φ f ∈ J) (hψ : ∀ f ∈ J, ψ f ∈ K) (q : ℕ) (z : Piece I q) :
    map J K ψ hψ q (map I J φ hφ q z) =
      map I K (ψ.comp φ) (fun f hf => hψ _ (hφ f hf)) q z := by
  obtain ⟨f, rfl⟩ := (next I q).mkQ_surjective z
  rfl

/-- Multiplication by the q-th power of the SPECIFIED generator. -/
def generatorLift (I : Ideal R) (w : I) (q : ℕ) : R →ₗ[R] Piece I q where
  toFun a := mk I q ⟨a * (w : R) ^ q,
    (I ^ q).mul_mem_left a (Ideal.pow_mem_pow w.property q)⟩
  map_add' a b := by
    rw [← map_add]
    congr 1
    exact Subtype.ext (add_mul _ _ _)
  map_smul' a b := by
    rw [← map_smul]
    congr 1
    exact Subtype.ext (mul_assoc _ _ _)

def generator (I : Ideal R) (w : I) (q : ℕ) : (R ⧸ I) →ₗ[R] Piece I q :=
  I.liftQ (generatorLift I w q) (by
    intro a ha
    apply (mk_eq_zero I q _).mpr
    rw [pow_succ']
    exact Ideal.mul_mem_mul ha (Ideal.pow_mem_pow w.property q))

@[simp] theorem generator_mk (I : Ideal R) (w : I) (q : ℕ) (a : R) :
    generator I w q (Ideal.Quotient.mk I a) = generatorLift I w q a := rfl

theorem mul_pow_injective (w : R)
    (hw : Function.Injective (fun a : R => a * w)) (q : ℕ) :
    Function.Injective (fun a : R => a * w ^ q) := by
  induction q with
  | zero => intro a b h; simpa only [pow_zero, mul_one] using h
  | succ q ih =>
    intro a b hab
    apply ih
    apply hw
    simpa only [pow_succ, ← mul_assoc] using hab

theorem mul_generator_pow_mem_next_iff (I : Ideal R) (w : I)
    (hgen : Ideal.span {(w : R)} = I)
    (hw : Function.Injective (fun a : R => a * (w : R))) (q : ℕ) (a : R) :
    a * (w : R) ^ q ∈ I ^ (q + 1) ↔ a ∈ I := by
  constructor
  · intro ha
    simp only [← hgen, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
    obtain ⟨b, hb⟩ := ha
    have he : a = (w : R) * b := mul_pow_injective (w : R) hw q (by
      change a * (w : R) ^ q = ((w : R) * b) * (w : R) ^ q
      rw [hb]; ring)
    rw [he]
    exact I.mul_mem_right b w.property
  · intro ha
    rw [pow_succ']
    exact Ideal.mul_mem_mul ha (Ideal.pow_mem_pow w.property q)

/-- The lci graded equivalence uses the chosen generator, not a generator
silently selected from principality. Cancellation is stated explicitly. -/
def generatorEquiv (I : Ideal R) (w : I)
    (hgen : Ideal.span {(w : R)} = I)
    (hw : Function.Injective (fun a : R => a * (w : R))) (q : ℕ) :
    (R ⧸ I) ≃ₗ[R] Piece I q :=
  LinearEquiv.ofBijective (generator I w q) ⟨by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (mul_generator_pow_mem_next_iff I w hgen hw q a).mp ((mk_eq_zero I q _).mp hz), by
    intro z
    obtain ⟨f, rfl⟩ := (next I q).mkQ_surjective z
    have hf := f.property
    simp only [← hgen, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hf
    obtain ⟨a, ha⟩ := hf
    refine ⟨Ideal.Quotient.mk I a, ?_⟩
    change mk I q _ = mk I q f
    congr 1
    exact Subtype.ext (by simpa [mul_comm] using ha.symm)⟩

/-- The specified-generator equivalence is linear over the reduced ring,
not merely over the ambient ring. -/
def generatorReduced (I : Ideal R) (w : I) (q : ℕ) : (R ⧸ I) →ₗ[R ⧸ I] Piece I q where
  toFun := generator I w q
  map_add' := (generator I w q).map_add
  map_smul' a b := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    change generator I w q (Ideal.Quotient.mk I a * Ideal.Quotient.mk I b) = _
    rw [← map_mul]
    change mk I q _ = a • mk I q _
    rw [← map_smul]
    congr 1
    exact Subtype.ext (mul_assoc _ _ _)

def generatorReducedEquiv (I : Ideal R) (w : I)
    (hgen : Ideal.span {(w : R)} = I)
    (hw : Function.Injective (fun a : R => a * (w : R))) (q : ℕ) :
    (R ⧸ I) ≃ₗ[R ⧸ I] Piece I q :=
  LinearEquiv.ofBijective (generatorReduced I w q) (generatorEquiv I w hgen hw q).bijective

/-- Replacing a defining equation by another inducing the SAME conormal
class changes its q-th power only in the next ideal power. -/
theorem pow_congr_next (I : Ideal R) (a b : I) (h : (a : R) - b ∈ I ^ 2) (q : ℕ) :
    (a : R) ^ q - (b : R) ^ q ∈ I ^ (q + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 := Ideal.mul_mem_mul a.property ih
    have h2 := Ideal.mul_mem_mul h (Ideal.pow_mem_pow b.property q)
    have hh1 : (a : R) * ((a : R) ^ q - (b : R) ^ q) ∈ I ^ (q + 1 + 1) := by
      simpa only [← pow_succ'] using h1
    have hh2 : ((a : R) - b) * (b : R) ^ q ∈ I ^ (q + 1 + 1) := by
      simpa only [← pow_add, Nat.add_comm 2 q, show q + 2 = q + 1 + 1 by omega] using h2
    convert (I ^ (q + 1 + 1)).add_mem hh1 hh2 using 1 <;> ring

theorem generator_congr (I : Ideal R) (a b : I) (h : (a : R) - b ∈ I ^ 2)
    (q : ℕ) (c : R ⧸ I) : generator I a q c = generator I b q c := by
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  apply (mk_eq_mk I q _ _).mpr
  change c * (a : R) ^ q - c * (b : R) ^ q ∈ I ^ (q + 1)
  rw [← mul_sub]
  exact (I ^ (q + 1)).mul_mem_left c (pow_congr_next I a b h q)

theorem generator_scalar_change (I : Ideal R) (a b : I) (t : R)
    (h : (a : R) - t * b ∈ I ^ 2) (q : ℕ) (c : R ⧸ I) :
    generator I a q c = generator I b q (Ideal.Quotient.mk I (t ^ q) * c) := by
  have hc := generator_congr I a ⟨t * b, I.mul_mem_left t b.property⟩ h q c
  rw [hc]
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  rw [← map_mul]
  change mk I q _ = mk I q _
  congr 1
  apply Subtype.ext
  change c * (t * (b : R)) ^ q = (t ^ q * c) * (b : R) ^ q
  ring

def onePowerInclusion (I : Ideal R) : ↥(I ^ 1) →ₗ[R] I :=
  Submodule.inclusion (by simp)

def oneToCotangent (I : Ideal R) : Piece I 1 →ₗ[R] I.Cotangent :=
  (next I 1).liftQ (I.toCotangent.comp (onePowerInclusion I)) (by
    intro f hf
    exact (I.toCotangent_eq_zero _).mpr hf)

theorem oneToCotangent_bijective (I : Ideal R) : Function.Bijective (oneToCotangent I) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨f, rfl⟩ := (next I 1).mkQ_surjective z
    exact (mk_eq_zero I 1 f).mpr ((I.toCotangent_eq_zero _).mp hz)
  · intro z
    obtain ⟨f, rfl⟩ := I.toCotangent_surjective z
    exact ⟨mk I 1 ⟨f, by simpa using f.property⟩, rfl⟩

/-- The degree-one piece is the PREEXISTING actual conormal module,
linearly over the reduced local ring. -/
def oneCotangentEquiv (I : Ideal R) : Piece I 1 ≃ₗ[R ⧸ I] I.Cotangent :=
  LinearEquiv.ofBijective
    { toFun := oneToCotangent I
      map_add' := (oneToCotangent I).map_add
      map_smul' := by
        intro a z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        exact (oneToCotangent I).map_smul a z }
    (oneToCotangent_bijective I)

theorem oneCotangentEquiv_generator (I : Ideal R) (w : I) :
    oneCotangentEquiv I (generator I w 1 1) = I.toCotangent w := by
  change I.toCotangent ⟨1 * (w : R) ^ 1, _⟩ = I.toCotangent w
  congr 1
  exact Subtype.ext (by simp)

end
end Ueda.Graded

