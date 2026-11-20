import RequestProject.External.FLT.Artin.Compat

/-!
# Place-theoretic API of Mathlib v4.33, emulated on Mathlib v4.28 (Artin-reciprocity port)

Part of the compatibility layer of the Artin-reciprocity port (see `Compat.lean`).

Between v4.28 and v4.33 Mathlib turned the type synonyms `WithAbs v`, `WithVal v`,
`InfinitePlace.Completion v` and `HeightOneSpectrum.adicCompletion K v` into one-field
structures, with accessors `ofAbs/toAbs`, `ofVal/toVal`, `toCompletion/ofCompletion`, and
transport equivalences `WithAbs.congr`, `WithVal.congr`, `Completion.equiv`, ….  On v4.28 the
corresponding types are still definitional synonyms, so this file provides those names as the
*identity* maps (all the stated simp lemmas hold by `rfl`).  The names, argument explicitness and
statements follow `Mathlib/Analysis/Normed/Ring/WithAbs.lean`,
`Mathlib/Topology/Algebra/Valued/WithVal.lean`,
`Mathlib/NumberTheory/NumberField/Completion/InfinitePlace.lean` and
`Mathlib/RingTheory/DedekindDomain/AdicValuation.lean` of Mathlib `db584cd6` (Apache-2.0).
-/

noncomputable section

/-! ### `WithAbs` -/

namespace WithAbs

section Semiring

variable {R S : Type*} [Semiring S] [PartialOrder S] [Semiring R] (v : AbsoluteValue R S)

/-- Converts an element of `R` to an element of `WithAbs v` (v4.33 constructor). -/
def toAbs (x : R) : WithAbs v := (WithAbs.equiv v).symm x

variable {v} in
/-- Converts an element of `WithAbs v` to an element of `R` (v4.33 projection). -/
def ofAbs (x : WithAbs v) : R := WithAbs.equiv v x

lemma ofAbs_toAbs (x : R) : ofAbs (toAbs v x) = x := rfl
@[simp] lemma toAbs_ofAbs (x : WithAbs v) : toAbs v (ofAbs x) = x := rfl
lemma ofAbs_surjective : Function.Surjective (ofAbs (v := v)) := fun x => ⟨toAbs v x, rfl⟩
lemma toAbs_surjective : Function.Surjective (toAbs v) := fun x => ⟨ofAbs x, rfl⟩
lemma ofAbs_injective : Function.Injective (ofAbs (v := v)) := fun _ _ h => h
lemma toAbs_injective : Function.Injective (toAbs v) := fun _ _ h => h
@[simp] lemma toAbs_zero : toAbs v (0 : R) = 0 := rfl
@[simp] lemma ofAbs_zero : ofAbs (0 : WithAbs v) = 0 := rfl
@[simp] lemma toAbs_one : toAbs v (1 : R) = 1 := rfl
@[simp] lemma ofAbs_one : ofAbs (1 : WithAbs v) = 1 := rfl
@[simp] lemma toAbs_add (x y : R) : toAbs v (x + y) = toAbs v x + toAbs v y := rfl
@[simp] lemma ofAbs_add (x y : WithAbs v) : ofAbs (x + y) = ofAbs x + ofAbs y := rfl
@[simp] lemma toAbs_mul (x y : R) : toAbs v (x * y) = toAbs v x * toAbs v y := rfl
@[simp] lemma ofAbs_mul (x y : WithAbs v) : ofAbs (x * y) = ofAbs x * ofAbs y := rfl
@[simp] lemma toAbs_eq_zero {x : R} : toAbs v x = 0 ↔ x = 0 := Iff.rfl
@[simp] lemma ofAbs_eq_zero {x : WithAbs v} : ofAbs x = 0 ↔ x = 0 := Iff.rfl
@[simp] lemma toAbs_pow (x : R) (n : ℕ) : toAbs v (x ^ n) = toAbs v x ^ n := rfl
@[simp] lemma ofAbs_pow (x : WithAbs v) (n : ℕ) : ofAbs (x ^ n) = ofAbs x ^ n := rfl
@[simp] lemma equiv_apply' (x : WithAbs v) : WithAbs.equiv v x = ofAbs x := rfl
@[simp] lemma equiv_symm_apply' (x : R) : (WithAbs.equiv v).symm x = toAbs v x := rfl

variable {T U : Type*} [Semiring T] [Semiring U] (w : AbsoluteValue T S) (u : AbsoluteValue U S)

/-- Lift a ring hom to `WithAbs`. -/
def map (f : R →+* T) : WithAbs v →+* WithAbs w :=
  (WithAbs.equiv w).symm.toRingHom.comp (f.comp (WithAbs.equiv v).toRingHom)

@[simp] theorem map_apply (f : R →+* T) (x : WithAbs v) : map v w f x = toAbs w (f x.ofAbs) := rfl

/-- Lift a `RingEquiv` to `WithAbs`. -/
def congr (f : R ≃+* T) : WithAbs v ≃+* WithAbs w :=
  ((WithAbs.equiv v).trans f).trans (WithAbs.equiv w).symm

@[simp] theorem congr_refl : congr v v (RingEquiv.refl R) = RingEquiv.refl (WithAbs v) := rfl
theorem congr_trans (f : R ≃+* T) (g : T ≃+* U) :
    congr v u (f.trans g) = (congr v w f).trans (congr w u g) := rfl
theorem congr_symm (f : R ≃+* T) : (congr v w f).symm = congr w v f.symm := rfl
@[simp] theorem congr_apply (f : R ≃+* T) (x : WithAbs v) :
    congr v w f x = toAbs w (f x.ofAbs) := rfl
@[simp] theorem congr_symm_apply (f : R ≃+* T) (x : WithAbs w) :
    (congr v w f).symm x = toAbs v (f.symm x.ofAbs) := rfl

end Semiring

section Ring

variable {R : Type*} [Ring R]

lemma norm_eq_apply_ofAbs (v : AbsoluteValue R ℝ) (x : WithAbs v) : ‖x‖ = v x.ofAbs := rfl
lemma norm_toAbs_eq (v : AbsoluteValue R ℝ) (x : R) : ‖toAbs v x‖ = v x := rfl

variable {S : Type*} [Semiring S] [PartialOrder S] (v : AbsoluteValue R S)

@[simp] lemma toAbs_sub (x y : R) : toAbs v (x - y) = toAbs v x - toAbs v y := rfl
@[simp] lemma ofAbs_sub (x y : WithAbs v) : ofAbs (x - y) = ofAbs x - ofAbs y := rfl
@[simp] lemma toAbs_neg (x : R) : toAbs v (-x) = - toAbs v x := rfl
@[simp] lemma ofAbs_neg (x : WithAbs v) : ofAbs (-x) = - ofAbs x := rfl

end Ring

section Field

variable {R S : Type*} [Semiring S] [PartialOrder S] [Field R] (v : AbsoluteValue R S)

@[simp] lemma toAbs_div (x y : R) : toAbs v (x / y) = toAbs v x / toAbs v y := rfl
@[simp] lemma ofAbs_div (x y : WithAbs v) : ofAbs (x / y) = ofAbs x / ofAbs y := rfl
@[simp] lemma toAbs_inv (x : R) : toAbs v x⁻¹ = (toAbs v x)⁻¹ := rfl
@[simp] lemma ofAbs_inv (x : WithAbs v) : ofAbs (x⁻¹) = (ofAbs x)⁻¹ := rfl

end Field

end WithAbs

/-! ### `WithVal` -/

namespace WithVal

variable {R Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] [Ring R] (v : Valuation R Γ₀)

/-- Converts an element of `R` to an element of `WithVal v` (v4.33 constructor). -/
def toVal (x : R) : WithVal v := (WithVal.equiv v).symm x

variable {v} in
/-- Converts an element of `WithVal v` to an element of `R` (v4.33 projection). -/
def ofVal (x : WithVal v) : R := WithVal.equiv v x

lemma ofVal_toVal (x : R) : ofVal (toVal v x) = x := rfl
@[simp] lemma toVal_ofVal (x : WithVal v) : toVal v (ofVal x) = x := rfl
lemma ofVal_surjective : Function.Surjective (ofVal (v := v)) := fun x => ⟨toVal v x, rfl⟩
lemma toVal_surjective : Function.Surjective (toVal v) := fun x => ⟨ofVal x, rfl⟩
lemma ofVal_injective : Function.Injective (ofVal (v := v)) := fun _ _ h => h
lemma toVal_injective : Function.Injective (toVal v) := fun _ _ h => h
lemma ofVal_bijective : Function.Bijective (ofVal (v := v)) :=
  ⟨ofVal_injective v, ofVal_surjective v⟩
lemma toVal_bijective : Function.Bijective (toVal v) := ⟨toVal_injective v, toVal_surjective v⟩
@[simp] lemma toVal_zero : toVal v 0 = 0 := rfl
@[simp] lemma ofVal_zero : ofVal (0 : WithVal v) = 0 := rfl
@[simp] lemma toVal_one : toVal v 1 = 1 := rfl
@[simp] lemma ofVal_one : ofVal (1 : WithVal v) = 1 := rfl
@[simp] lemma toVal_add (x y : R) : toVal v (x + y) = toVal v x + toVal v y := rfl
@[simp] lemma ofVal_add (x y : WithVal v) : ofVal (x + y) = ofVal x + ofVal y := rfl
@[simp] lemma toVal_sub (x y : R) : toVal v (x - y) = toVal v x - toVal v y := rfl
@[simp] lemma ofVal_sub (x y : WithVal v) : ofVal (x - y) = ofVal x - ofVal y := rfl
@[simp] lemma toVal_mul (x y : R) : toVal v (x * y) = toVal v x * toVal v y := rfl
@[simp] lemma ofVal_mul (x y : WithVal v) : ofVal (x * y) = ofVal x * ofVal y := rfl
@[simp] lemma toVal_neg (x : R) : toVal v (-x) = -toVal v x := rfl
@[simp] lemma ofVal_neg (x : WithVal v) : ofVal (-x) = -ofVal x := rfl
@[simp] lemma toVal_pow (x : R) (n : ℕ) : toVal v (x ^ n) = (toVal v x) ^ n := rfl
@[simp] lemma ofVal_pow (x : WithVal v) (n : ℕ) : ofVal (x ^ n) = (ofVal x) ^ n := rfl
@[simp] lemma toVal_eq_zero (x : R) : toVal v x = 0 ↔ x = 0 := Iff.rfl
@[simp] lemma ofVal_eq_zero (x : WithVal v) : ofVal x = 0 ↔ x = 0 := Iff.rfl
@[simp] lemma equiv_apply' (x : WithVal v) : WithVal.equiv v x = ofVal x := rfl
@[simp] lemma equiv_symm_apply' (x : R) : (WithVal.equiv v).symm x = toVal v x := rfl

@[simp] lemma valuation_toVal (x : R) : WithVal.valuation v (toVal v x) = v x := rfl
@[simp] lemma valuation_apply_eq_ofVal (x : WithVal v) : WithVal.valuation v x = v x.ofVal := rfl
theorem apply_ofVal (r : WithVal v) : v r.ofVal = Valued.v r := rfl
@[simp] theorem valued_toVal (r : R) : Valued.v (toVal v r) = v r := rfl

variable {S : Type*} [Ring S] {Γ'₀ : Type*} [LinearOrderedCommGroupWithZero Γ'₀]
  (w : Valuation S Γ'₀)

/-- Lift a ring hom to `WithVal`. -/
def map (f : R →+* S) : WithVal v →+* WithVal w :=
  (WithVal.equiv w).symm.toRingHom.comp (f.comp (WithVal.equiv v))

@[simp] theorem map_apply (f : R →+* S) (x : WithVal v) : map v w f x = toVal w (f x.ofVal) := rfl

/-- Lift a `RingEquiv` to `WithVal`. -/
def congr (f : R ≃+* S) : WithVal v ≃+* WithVal w :=
  ((WithVal.equiv v).trans f).trans (WithVal.equiv w).symm

@[simp] theorem congr_refl : congr v v (.refl R) = .refl (WithVal v) := rfl
theorem congr_symm (f : R ≃+* S) : (congr v w f).symm = congr w v f.symm := rfl
@[simp] theorem congr_apply (f : R ≃+* S) (x : WithVal v) :
    congr v w f x = toVal w (f x.ofVal) := rfl
@[simp] theorem congr_symm_apply (f : R ≃+* S) (x : WithVal w) :
    (congr v w f).symm x = toVal v (f.symm x.ofVal) := rfl

end WithVal

/-! ### Archimedean completions -/

namespace NumberField.InfinitePlace.Completion

variable {K : Type*} [Field K] (v : NumberField.InfinitePlace K)

/- On v4.28 `v.Completion` is `UniformSpace.Completion (WithAbs v.1)` with a `NormedField`
structure from `CompletableTopField`.  Without these shortcuts, instance search for the algebraic
structures on `v.Completion` (e.g. `CommMonoid`) wanders into the categorical `CommGrpObj` path and
times out in the donor files.  They are definitionally the `NormedField` ones. -/
noncomputable instance (priority := high) instFieldPort : Field v.Completion :=
  NormedField.toField
noncomputable instance (priority := high) instCommRingPort : CommRing v.Completion :=
  Field.toCommRing
noncomputable instance (priority := high) instCommMonoidPort : CommMonoid v.Completion :=
  CommRing.toCommMonoid
noncomputable instance (priority := high) instRingPort : Ring v.Completion :=
  CommRing.toRing
noncomputable instance (priority := high) instCommSemiringPort : CommSemiring v.Completion :=
  CommRing.toCommSemiring
noncomputable instance (priority := high) instSemiringPort : Semiring v.Completion :=
  CommSemiring.toSemiring
noncomputable instance (priority := high) instAddCommGroupPort : AddCommGroup v.Completion :=
  Ring.toAddCommGroup
noncomputable instance (priority := high) instIsUniformAddGroupWithAbsPort :
    IsUniformAddGroup (WithAbs v.1) :=
  inferInstance

variable {v} in
/-- The underlying element of `v.1.Completion` (v4.33 projection; the identity on v4.28). -/
def toCompletion (x : v.Completion) : v.1.Completion := x

variable {v} in
/-- Wrap an element of `v.1.Completion` into `v.Completion` (v4.33 constructor). -/
def ofCompletion (x : v.1.Completion) : v.Completion := x

/-- `toCompletion` and `ofCompletion` as an equivalence. -/
def equivCompletion : v.Completion ≃ v.1.Completion := Equiv.refl _

/-- `toCompletion` as a ring isomorphism onto the underlying completion. -/
def equiv : v.Completion ≃+* v.1.Completion := RingEquiv.refl _

@[simp] lemma equiv_apply (x : v.Completion) : equiv v x = x.toCompletion := rfl
@[simp] lemma equiv_symm_apply (x : v.1.Completion) : (equiv v).symm x = ofCompletion x := rfl
@[simp] lemma toCompletion_ofCompletion (x : v.1.Completion) :
    toCompletion (ofCompletion x : v.Completion) = x := rfl
@[simp] lemma ofCompletion_toCompletion (x : v.Completion) :
    ofCompletion x.toCompletion = x := rfl
@[simp] lemma toCompletion_zero : (0 : v.Completion).toCompletion = 0 := rfl
@[simp] lemma toCompletion_one : (1 : v.Completion).toCompletion = 1 := rfl
@[simp] lemma toCompletion_add (x y : v.Completion) :
    (x + y).toCompletion = x.toCompletion + y.toCompletion := rfl
@[simp] lemma toCompletion_mul (x y : v.Completion) :
    (x * y).toCompletion = x.toCompletion * y.toCompletion := rfl
@[ext] theorem ext {v : InfinitePlace K} {x y : v.Completion}
    (h : x.toCompletion = y.toCompletion) : x = y := h
theorem toCompletion_surjective : Function.Surjective (toCompletion (v := v)) :=
  fun x => ⟨x, rfl⟩
theorem ofCompletion_surjective : Function.Surjective (ofCompletion (v := v)) :=
  fun x => ⟨x, rfl⟩
@[simp] lemma norm_toCompletion (x : v.Completion) : ‖x.toCompletion‖ = ‖x‖ := rfl
@[simp] lemma norm_ofCompletion (x : v.1.Completion) :
    ‖(ofCompletion x : v.Completion)‖ = ‖x‖ := rfl
theorem continuous_toCompletion : Continuous (toCompletion (v := v)) := continuous_id
theorem continuous_ofCompletion : Continuous (ofCompletion (v := v)) := continuous_id
@[simp] lemma coe_toCompletion (x : WithAbs v.1) :
    toCompletion (x : v.Completion) = (x : v.1.Completion) := rfl
theorem continuous_coe : Continuous ((↑) : WithAbs v.1 → v.Completion) :=
  UniformSpace.Completion.continuous_coe _
theorem denseRange_coe : DenseRange ((↑) : WithAbs v.1 → v.Completion) :=
  UniformSpace.Completion.denseRange_coe

/-- Induction on the completion at an infinite place (v4.33 name). -/
@[elab_as_elim]
theorem induction_on {p : v.Completion → Prop} (x : v.Completion) (hp : IsClosed {x | p x})
    (ih : ∀ a : WithAbs v.1, p a) : p x :=
  UniformSpace.Completion.induction_on (p := p) x hp ih

end NumberField.InfinitePlace.Completion

/-! ### Adic completions -/

namespace IsDedekindDomain.HeightOneSpectrum.adicCompletion

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

variable {K v} in
/-- The underlying element of `(v.valuation K).Completion` (v4.33 projection; identity here). -/
def toCompletion (x : v.adicCompletion K) : (v.valuation K).Completion := x

variable {K v} in
/-- Wrap an element of `(v.valuation K).Completion` into `adicCompletion` (v4.33 constructor). -/
def ofCompletion (x : (v.valuation K).Completion) : v.adicCompletion K := x

/-- `toCompletion` and `ofCompletion` as an equivalence. -/
def equivCompletion : v.adicCompletion K ≃ (v.valuation K).Completion := Equiv.refl _

/-- `toCompletion` as a ring isomorphism onto the underlying completion. -/
def equiv : v.adicCompletion K ≃+* (v.valuation K).Completion := RingEquiv.refl _

@[simp] lemma equiv_apply (x : v.adicCompletion K) : equiv K v x = x.toCompletion := rfl
@[simp] lemma equiv_symm_apply (x : (v.valuation K).Completion) :
    (equiv K v).symm x = ofCompletion x := rfl
@[simp] lemma toCompletion_ofCompletion (x : (v.valuation K).Completion) :
    toCompletion (ofCompletion x : v.adicCompletion K) = x := rfl
@[simp] lemma ofCompletion_toCompletion (x : v.adicCompletion K) :
    ofCompletion x.toCompletion = x := rfl
@[simp] lemma toCompletion_zero : (0 : v.adicCompletion K).toCompletion = 0 := rfl
@[simp] lemma toCompletion_one : (1 : v.adicCompletion K).toCompletion = 1 := rfl
@[simp] lemma toCompletion_add (x y : v.adicCompletion K) :
    (x + y).toCompletion = x.toCompletion + y.toCompletion := rfl
@[simp] lemma toCompletion_mul (x y : v.adicCompletion K) :
    (x * y).toCompletion = x.toCompletion * y.toCompletion := rfl
theorem toCompletion_surjective : Function.Surjective (toCompletion (K := K) (v := v)) :=
  fun x => ⟨x, rfl⟩
theorem ofCompletion_surjective : Function.Surjective (ofCompletion (K := K) (v := v)) :=
  fun x => ⟨x, rfl⟩
theorem valuedAdicCompletion_def {x : v.adicCompletion K} :
    Valued.v x = Valued.extensionValuation x.toCompletion := rfl
@[simp] theorem valued_toCompletion (x : v.adicCompletion K) :
    Valued.v x.toCompletion = Valued.v x := rfl
@[simp] theorem valued_ofCompletion (y : (v.valuation K).Completion) :
    Valued.v (ofCompletion y : v.adicCompletion K) = Valued.v y := rfl
@[ext] theorem ext {x y : v.adicCompletion K} (h : x.toCompletion = y.toCompletion) : x = y := h
@[simp] lemma coe_toCompletion (k : K) :
    toCompletion (↑k : v.adicCompletion K) = (k : (v.valuation K).Completion) := rfl
theorem continuous_toCompletion : Continuous (toCompletion (K := K) (v := v)) := continuous_id
theorem continuous_ofCompletion : Continuous (ofCompletion (K := K) (v := v)) := continuous_id

end IsDedekindDomain.HeightOneSpectrum.adicCompletion

/-! ### `HeightOneSpectrum.comap` (v4.33, `Mathlib/RingTheory/DedekindDomain/Ideal/Lemmas.lean`) -/

namespace IsDedekindDomain.HeightOneSpectrum

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A surjective ring homomorphism `f : R →+* S` induces a map from `HeightOneSpectrum S` to
`HeightOneSpectrum R` sending `v` to `v.asIdeal.comap f`. -/
@[simps]
def comap (f : R →+* S) (hf : Function.Surjective f) (v : HeightOneSpectrum S) :
    HeightOneSpectrum R where
  asIdeal := v.asIdeal.comap f
  isPrime := v.asIdeal.comap_isPrime f
  ne_bot := fun h => v.ne_bot (by
    rw [← Ideal.map_comap_of_surjective f hf v.asIdeal, h, Ideal.map_bot])

end IsDedekindDomain.HeightOneSpectrum

/-! ### Primed ramification indices and inertia degrees (v4.33 names)

Mathlib v4.33 renamed the classical `Ideal.ramificationIdx (algebraMap R S) p P` and
`Ideal.inertiaDeg p P` to `Ideal.ramificationIdx' p P` and `Ideal.inertiaDeg' p P`
(`Mathlib/NumberTheory/RamificationInertia/{Ramification,Inertia}.lean`), reusing the unprimed
names for a new localisation-based theory.  Here the primed names are abbreviations of the
v4.28 definitions; the new unprimed theory is *not* backported. -/

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (p : Ideal R) (P : Ideal S)

/-- v4.33 `Ideal.ramificationIdx'` = v4.28 `Ideal.ramificationIdx (algebraMap R S)`. -/
noncomputable abbrev ramificationIdx' : ℕ := Ideal.ramificationIdx (algebraMap R S) p P

/-- v4.33 `Ideal.inertiaDeg'` = v4.28 `Ideal.inertiaDeg`. -/
noncomputable abbrev inertiaDeg' : ℕ := Ideal.inertiaDeg p P

theorem inertiaDeg'_algebraMap [P.LiesOver p] [p.IsMaximal] :
    inertiaDeg' p P = Module.finrank (R ⧸ p) (S ⧸ P) :=
  Ideal.inertiaDeg_algebraMap p P

theorem inertiaDeg'_pos [p.IsMaximal] [Module.Finite R S] [P.LiesOver p] : 0 < inertiaDeg' p P :=
  Ideal.inertiaDeg_pos p P

variable {p P}

theorem ramificationIdx'_eq_normalizedFactors_count [IsDedekindDomain S] [DecidableEq (Ideal S)]
    (hp0 : map (algebraMap R S) p ≠ ⊥) (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    ramificationIdx' p P = (UniqueFactorizationMonoid.normalizedFactors
      (map (algebraMap R S) p)).count P :=
  Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count hp0 hP hP0

theorem ramificationIdx'_eq_multiplicity [IsDedekindDomain S]
    (hp : map (algebraMap R S) p ≠ ⊥) (hP : P.IsPrime) :
    ramificationIdx' p P = multiplicity P (Ideal.map (algebraMap R S) p) :=
  Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity hp hP

theorem ramificationIdx'_ne_zero [IsDedekindDomain S] (hp0 : map (algebraMap R S) p ≠ ⊥)
    (hP : P.IsPrime) (le : map (algebraMap R S) p ≤ P) : ramificationIdx' p P ≠ 0 :=
  Ideal.IsDedekindDomain.ramificationIdx_ne_zero hp0 hP le


namespace IsDedekindDomain

theorem ramificationIdx'_eq_normalizedFactors_count [IsDedekindDomain S] [DecidableEq (Ideal S)]
    (hp0 : map (algebraMap R S) p ≠ ⊥) (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    ramificationIdx' p P = (UniqueFactorizationMonoid.normalizedFactors
      (map (algebraMap R S) p)).count P :=
  Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count hp0 hP hP0

theorem ramificationIdx'_eq_multiplicity [IsDedekindDomain S]
    (hp : map (algebraMap R S) p ≠ ⊥) (hP : P.IsPrime) :
    ramificationIdx' p P = multiplicity P (Ideal.map (algebraMap R S) p) :=
  Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity hp hP

theorem ramificationIdx'_ne_zero [IsDedekindDomain S] (hp0 : map (algebraMap R S) p ≠ ⊥)
    (hP : P.IsPrime) (le : map (algebraMap R S) p ≤ P) : ramificationIdx' p P ≠ 0 :=
  Ideal.IsDedekindDomain.ramificationIdx_ne_zero hp0 hP le

end IsDedekindDomain

end Ideal

/-! ### `HeightOneSpectrum.under` (v4.33, `Mathlib/RingTheory/DedekindDomain/Ideal/Lemmas.lean`) -/

namespace IsDedekindDomain.HeightOneSpectrum

variable (A : Type*) [CommRing A] [Nontrivial A]

/-- The pullback of a height one prime in `B` to `A`. -/
@[simps]
def under {B : Type*} [CommRing B] [IsDomain B] [Algebra A B] [Algebra.IsIntegral A B]
    (w : HeightOneSpectrum B) : HeightOneSpectrum A where
  asIdeal := w.asIdeal.under A
  isPrime := Ideal.IsPrime.under A w.asIdeal
  ne_bot := mt Ideal.eq_bot_of_comap_eq_bot w.ne_bot

end IsDedekindDomain.HeightOneSpectrum

namespace WithVal

theorem algebraMap_right_apply {R T : Type*} [CommSemiring R] [CommRing T] [Algebra R T]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation T Γ₀} (x : R) :
    algebraMap R (WithVal v) x = toVal v (algebraMap R T x) := rfl

end WithVal

open scoped Classical in
/-- The donor states `Associates.count` facts for ideals, relying on a `DecidableEq` instance on
`Associates (Ideal R)` that Mathlib v4.28 does not find; supply the classical one.  It has high
priority so that it is also the one found under the `classical` tactic, and it unfolds to the very
term that `open scoped Classical` produces in Mathlib (e.g. in `intValuationDef`). -/
noncomputable instance (priority := 2000) Associates.instDecidableEqIdealPort {R : Type*}
    [CommSemiring R] : DecidableEq (Associates (Ideal R)) :=
  inferInstance

/-- Companion of `Associates.instDecidableEqIdealPort` for the irreducibility test in
`Associates.count`. -/
noncomputable instance (priority := 2000) Associates.instDecidableIrreducibleIdealPort {R : Type*}
    [CommSemiring R] (p : Associates (Ideal R)) : Decidable (Irreducible p) :=
  Classical.propDecidable _

namespace WithVal

theorem algebraMap_left_apply {R T : Type*} [CommRing R] [Ring T] [Algebra R T]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation R Γ₀} (x : WithVal v) :
    algebraMap (WithVal v) T x = algebraMap R T x.ofVal := rfl

end WithVal

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

/-- v4.33 `adicCompletion.valued_coe`. -/
theorem adicCompletion.valued_coe (k : K) :
    Valued.v (↑k : v.adicCompletion K) = v.valuation K k :=
  valuedAdicCompletion_eq_valuation' v k

/-- v4.33 `HeightOneSpectrum.denseRange_algebraMap`. -/
theorem denseRange_algebraMap : DenseRange (algebraMap K (v.adicCompletion K)) :=
  UniformSpace.Completion.denseRange_coe (α := WithVal (v.valuation K))

end IsDedekindDomain.HeightOneSpectrum
