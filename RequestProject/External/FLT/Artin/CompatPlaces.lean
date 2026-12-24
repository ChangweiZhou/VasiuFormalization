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
-- Mathlib Dec 2026: the classical (v4.28) ramification index and inertia degree are now the
-- deprecated primed definitions; this layer keeps their meaning under the V428 names.
set_option linter.deprecated false

/-! ### `WithAbs` -/

namespace WithAbs

section Semiring

variable {R S : Type*} [Semiring S] [PartialOrder S] [Semiring R] (v : AbsoluteValue R S)

variable {v} in

@[simp] lemma equiv_apply' (x : WithAbs v) : WithAbs.equiv v x = ofAbs x := rfl
@[simp] lemma equiv_symm_apply' (x : R) : (WithAbs.equiv v).symm x = toAbs v x := rfl

variable {T U : Type*} [Semiring T] [Semiring U] (w : AbsoluteValue T S) (u : AbsoluteValue U S)

end Semiring

section Ring

variable {R : Type*} [Ring R]

variable {S : Type*} [Semiring S] [PartialOrder S] (v : AbsoluteValue R S)

end Ring

section Field

variable {R S : Type*} [Semiring S] [PartialOrder S] [Field R] (v : AbsoluteValue R S)

end Field

end WithAbs

/-! ### `WithVal` -/

namespace WithVal

variable {R Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] [Ring R] (v : Valuation R Γ₀)

variable {v} in

@[simp] lemma equiv_apply' (x : WithVal v) : WithVal.equiv v x = ofVal x := rfl
@[simp] lemma equiv_symm_apply' (x : R) : (WithVal.equiv v).symm x = toVal v x := rfl

variable {S : Type*} [Ring S] {Γ'₀ : Type*} [LinearOrderedCommGroupWithZero Γ'₀]
  (w : Valuation S Γ'₀)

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

@[simp] lemma equiv_symm_apply (x : v.1.Completion) : (equiv v).symm x = ofCompletion x := rfl

end NumberField.InfinitePlace.Completion

/-! ### Adic completions -/

namespace IsDedekindDomain.HeightOneSpectrum.adicCompletion

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

@[simp] lemma equiv_symm_apply (x : (v.valuation K).Completion) :
    (equiv K v).symm x = ofCompletion x := rfl

end IsDedekindDomain.HeightOneSpectrum.adicCompletion

/-! ### `HeightOneSpectrum.comap` (v4.33, `Mathlib/RingTheory/DedekindDomain/Ideal/Lemmas.lean`) -/

namespace IsDedekindDomain.HeightOneSpectrum

variable {R S : Type*} [CommRing R] [CommRing S]

end IsDedekindDomain.HeightOneSpectrum

/-! ### Primed ramification indices and inertia degrees (v4.33 names)

Mathlib v4.33 renamed the classical `Ideal.ramificationIdx (algebraMap R S) p P` and
`Ideal.inertiaDeg p P` to `Ideal.ramificationIdx' p P` and `Ideal.inertiaDeg' p P` (here renamed `ramificationIdxV428`, `inertiaDegV428`)
(`Mathlib/NumberTheory/RamificationInertia/{Ramification,Inertia}.lean`), reusing the unprimed
names for a new localisation-based theory.  Here the primed names are abbreviations of the
v4.28 definitions; the new unprimed theory is *not* backported. -/

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (p : Ideal R) (P : Ideal S)

/-- The v4.28 classical ramification index `Ideal.ramificationIdx (algebraMap R S) p P`.
Mathlib v4.31.0 uses the name `Ideal.ramificationIdx'` for a different (localisation-based)
definition, so the repo's old primed abbreviation is renamed to keep its meaning. -/
noncomputable abbrev ramificationIdxV428 : ℕ := Ideal.ramificationIdx' p P

/-- The v4.28 classical inertia degree `Ideal.inertiaDeg p P` (see `ramificationIdxV428`). -/
noncomputable abbrev inertiaDegV428 : ℕ := Ideal.inertiaDeg' p P

theorem inertiaDegV428_pos [p.IsMaximal] [Module.Finite R S] [P.LiesOver p] :
    0 < inertiaDegV428 p P :=
  Ideal.inertiaDeg'_pos p P

theorem inertiaDegV428_algebraMap [P.LiesOver p] [p.IsMaximal] :
    inertiaDegV428 p P = Module.finrank (R ⧸ p) (S ⧸ P) :=
  Ideal.inertiaDeg'_algebraMap p P

variable {p P}

theorem ramificationIdxV428_eq_normalizedFactors_count [IsDedekindDomain S] [DecidableEq (Ideal S)]
    (hp0 : map (algebraMap R S) p ≠ ⊥) (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    ramificationIdxV428 p P = (UniqueFactorizationMonoid.normalizedFactors
      (map (algebraMap R S) p)).count P := by
  convert Ideal.IsDedekindDomain.ramificationIdx'_eq_normalizedFactors_count hp0 hP hP0

theorem ramificationIdxV428_eq_multiplicity [IsDedekindDomain S]
    (hp : map (algebraMap R S) p ≠ ⊥) (hP : P.IsPrime) :
    ramificationIdxV428 p P = multiplicity P (Ideal.map (algebraMap R S) p) :=
  Ideal.IsDedekindDomain.ramificationIdx'_eq_multiplicity hp hP

theorem ramificationIdxV428_ne_zero [IsDedekindDomain S] (hp0 : map (algebraMap R S) p ≠ ⊥)
    (hP : P.IsPrime) (le : map (algebraMap R S) p ≤ P) : ramificationIdxV428 p P ≠ 0 :=
  Ideal.IsDedekindDomain.ramificationIdx'_ne_zero hp0 hP le

namespace IsDedekindDomain

theorem ramificationIdxV428_eq_normalizedFactors_count [IsDedekindDomain S] [DecidableEq (Ideal S)]
    (hp0 : map (algebraMap R S) p ≠ ⊥) (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    ramificationIdxV428 p P = (UniqueFactorizationMonoid.normalizedFactors
      (map (algebraMap R S) p)).count P := by
  convert Ideal.IsDedekindDomain.ramificationIdx'_eq_normalizedFactors_count hp0 hP hP0

theorem ramificationIdxV428_eq_multiplicity [IsDedekindDomain S]
    (hp : map (algebraMap R S) p ≠ ⊥) (hP : P.IsPrime) :
    ramificationIdxV428 p P = multiplicity P (Ideal.map (algebraMap R S) p) :=
  Ideal.IsDedekindDomain.ramificationIdx'_eq_multiplicity hp hP

theorem ramificationIdxV428_ne_zero [IsDedekindDomain S] (hp0 : map (algebraMap R S) p ≠ ⊥)
    (hP : P.IsPrime) (le : map (algebraMap R S) p ≤ P) : ramificationIdxV428 p P ≠ 0 :=
  Ideal.IsDedekindDomain.ramificationIdx'_ne_zero hp0 hP le

end IsDedekindDomain

end Ideal

/-! ### `HeightOneSpectrum.under` (v4.33, `Mathlib/RingTheory/DedekindDomain/Ideal/Lemmas.lean`) -/

namespace IsDedekindDomain.HeightOneSpectrum

variable (A : Type*) [CommRing A] [Nontrivial A]

end IsDedekindDomain.HeightOneSpectrum

namespace WithVal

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

end WithVal

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

end IsDedekindDomain.HeightOneSpectrum
