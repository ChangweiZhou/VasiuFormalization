import RequestProject.Verified.TwoGroupTowerBaseEndpoints
import RequestProject.Conditional.SimultaneousAdjacentBaseChange

/-!
# The padded canonical global/completed stage family (new-prompt Round: Prompt 1)

The eventual raw completed two-group system is indexed by *every* natural number
`i : ℕ` (see `RawCompletedStageSystem.semilocalStageMap`), whereas the global
adjacent invariant map exists only for `i < T.n` (Issue B).  Rather than invent an
adjacent invariant map beyond the finite tower, we **pad** the finite tower: the
canonical stage index is `min i T.n`, so stages are constant after `T.n` and the
later transition maps will be identities.

Contents:

* `canonicalStageIndex T i = min i T.n`, with the arithmetic lemmas
  `canonicalStageIndex_of_le/of_lt/zero/length/succ_of_lt/succ_of_not_lt`.
* `CanonicalGlobalStage T i = StageRing T (canonicalStageIndex T i)` — the padded
  global invariant stage.
* `CanonicalRawCompletedStage T p R i` — its double base change
  `R ⊗_{A_p} (A_p ⊗_A A_i)` along `A → A_p → R` (with `A_p = Localization.AtPrime p`
  and completed base `R`).

No raw tower structure is assembled here (that is Prompts 2–4).  The
`A`-algebra structure on each global stage is installed **locally** via
`TwoGroupTower.stageBaseAlgebra`, never as a global instance.
-/

namespace VasiuICM.Conditional

open scoped TensorProduct
open VasiuICM.Verified

variable {A B G : Type*} [CommRing A] [CommRing B] [Group G] [Finite G]
  [MulSemiringAction G B] [Algebra A B] [SMulCommClass G A B]

/-- **The padded canonical stage index** `min i T.n` (Issue B).

Stages and sections are constant after `T.n`; transition maps after the last
stage are identities.  This keeps the raw-system interface (indexed by all
`i : ℕ`) without inventing an adjacent invariant map beyond the finite tower. -/
def canonicalStageIndex (T : TwoGroupTower B G) (i : ℕ) : ℕ :=
  min i T.n

theorem canonicalStageIndex_of_le (T : TwoGroupTower B G) {i : ℕ} (hi : i ≤ T.n) :
    canonicalStageIndex T i = i := by
  simp [canonicalStageIndex]; omega

theorem canonicalStageIndex_of_lt (T : TwoGroupTower B G) {i : ℕ} (hi : i < T.n) :
    canonicalStageIndex T i = i := by
  simp [canonicalStageIndex]; omega

@[simp] theorem canonicalStageIndex_zero (T : TwoGroupTower B G) :
    canonicalStageIndex T 0 = 0 := by
  simp [canonicalStageIndex]

@[simp] theorem canonicalStageIndex_length (T : TwoGroupTower B G) :
    canonicalStageIndex T T.n = T.n := by
  simp [canonicalStageIndex]

theorem canonicalStageIndex_succ_of_lt (T : TwoGroupTower B G) {i : ℕ}
    (hi : i < T.n) :
    canonicalStageIndex T (i + 1) = canonicalStageIndex T i + 1 := by
  simp [canonicalStageIndex]; omega

theorem canonicalStageIndex_succ_of_not_lt (T : TwoGroupTower B G) {i : ℕ}
    (hi : ¬ i < T.n) :
    canonicalStageIndex T (i + 1) = canonicalStageIndex T i := by
  simp [canonicalStageIndex]; omega

/-- **The padded canonical global stage** `A_{min i n}` (Issue B).

For `i < T.n` this is the honest invariant stage `A_i`; for `i ≥ T.n` it is the
terminal stage `A_n`, held constant. -/
abbrev CanonicalGlobalStage (T : TwoGroupTower B G) (i : ℕ) : Type _ :=
  T.StageRing (canonicalStageIndex T i)

/-- **The canonical raw completed stage** `R ⊗_{A_p} (A_p ⊗_A A_{min i n})`.

The double base change of the padded global invariant stage
`CanonicalGlobalStage T i = T.StageRing (canonicalStageIndex T i)` along
`A → A_p → R`, where `A_p = Localization.AtPrime p` and `R` is the completed
base.  (We spell the inner factor as `T.StageRing (canonicalStageIndex T i)`
rather than `CanonicalGlobalStage T i`; they are definitionally equal, but the
former keeps the tensor's `Algebra`/`Semiring` instances resolvable downstream.)
The `A`-algebra structure on the global stage is installed locally via
`TwoGroupTower.stageBaseAlgebra`; it is never declared as a global instance. -/
abbrev CanonicalRawCompletedStage (T : TwoGroupTower B G) (p : Ideal A)
    [p.IsPrime]
    (R : Type*) [CommRing R] [Algebra (Localization.AtPrime p) R] (i : ℕ) :
    Type _ :=
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  TensorProduct (Localization.AtPrime p) R
    (TensorProduct A (Localization.AtPrime p) (T.StageRing (canonicalStageIndex T i)))

/-- **Index-congruence `A`-algebra map** between two stage rings with equal
index.  When `a = b` the invariant subrings coincide, so this is the canonical
identity identification, packaged as an `A`-algebra map (its underlying element
map is the identity on `B`). -/
noncomputable def stageCongrAlgHom (T : TwoGroupTower B G) {a b : ℕ} (h : a = b) :
    letI := T.stageBaseAlgebra (A := A) a
    letI := T.stageBaseAlgebra (A := A) b
    T.StageRing a →ₐ[A] T.StageRing b :=
  letI := T.stageBaseAlgebra (A := A) a
  letI := T.stageBaseAlgebra (A := A) b
  { Subring.inclusion (le_of_eq (by rw [h]) : T.invRing a ≤ T.invRing b) with
    commutes' := fun r => by apply Subtype.ext; rfl }

/-- **The padded global transition map** `A_{min i n} →ₐ[A] A_{min (i+1) n}`.

For `i < T.n` it is the honest adjacent map `T.adjacentAlgHom hi` (conjugated by
the index-congruence identifications), for `i ≥ T.n` it is the identity between the
two (equal) terminal stages. -/
noncomputable def canonicalGlobalStageMap (T : TwoGroupTower B G) (i : ℕ) :
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i+1))
    T.StageRing (canonicalStageIndex T i) →ₐ[A] T.StageRing (canonicalStageIndex T (i+1)) := by
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i+1))
  by_cases hi : i < T.n
  · have e1 : canonicalStageIndex T i = i := canonicalStageIndex_of_lt T hi
    have e2 : canonicalStageIndex T (i+1) = i + 1 := by
      rw [canonicalStageIndex_succ_of_lt T hi, e1]
    letI := T.stageBaseAlgebra (A := A) i
    letI := T.stageBaseAlgebra (A := A) (i+1)
    exact (stageCongrAlgHom T e2.symm).comp
      ((T.adjacentAlgHom hi).comp (stageCongrAlgHom T e1))
  · have e : canonicalStageIndex T (i+1) = canonicalStageIndex T i :=
      canonicalStageIndex_succ_of_not_lt T hi
    exact stageCongrAlgHom T e.symm

/-- **Underlying-element formula for the padded global transition map.**

All branches of `canonicalGlobalStageMap` are compositions of subring inclusions
(the index-congruence maps and, when `i < T.n`, the adjacent inclusion), so the
map is the identity on underlying elements of `B`.  This unifies the `i < T.n`
and `i ≥ T.n` cases. -/
@[simp] theorem canonicalGlobalStageMap_coe (T : TwoGroupTower B G) (i : ℕ)
    (x : T.StageRing (canonicalStageIndex T i)) :
    ((canonicalGlobalStageMap (A := A) T i x :
        T.StageRing (canonicalStageIndex T (i+1))) : B) = (x : B) := by
  rw [canonicalGlobalStageMap]
  by_cases hi : i < T.n
  · simp only [hi, dif_pos]; rfl
  · simp only [hi, dif_neg, not_false_iff]; rfl

/-- **After the last stage the padded global transition map is the
index-congruence identity** (Issue B: no adjacent map is invented past `T.n`). -/
theorem canonicalGlobalStageMap_of_not_lt (T : TwoGroupTower B G) {i : ℕ}
    (hi : ¬ i < T.n) :
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i+1))
    canonicalGlobalStageMap (A := A) T i
      = stageCongrAlgHom T (canonicalStageIndex_succ_of_not_lt T hi).symm := by
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i+1))
  rw [canonicalGlobalStageMap]
  simp only [hi, dif_neg, not_false_iff]

/-- **The canonical raw completed transition map**
`CanonicalRawCompletedStage i →ₐ[R] CanonicalRawCompletedStage (i+1)`.

The double base change (along `A → A_p → R`) of the padded global transition map
`canonicalGlobalStageMap`.  For `i < T.n` this is the double base change of the
adjacent map; for `i ≥ T.n` both padded stages have index `T.n`, so it is the
identity. -/
noncomputable def canonicalRawCompletedStageMap (T : TwoGroupTower B G) (p : Ideal A)
    [p.IsPrime] (R : Type*) [CommRing R] [Algebra (Localization.AtPrime p) R]
    (i : ℕ) :
    CanonicalRawCompletedStage T p R i →ₐ[R] CanonicalRawCompletedStage T p R (i+1) :=
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i+1))
  Algebra.TensorProduct.map (AlgHom.id R R)
    (Algebra.TensorProduct.map
      (AlgHom.id (Localization.AtPrime p) (Localization.AtPrime p))
      (canonicalGlobalStageMap T i))

/-- **Pure-tensor formula for the canonical raw completed transition map.** -/
@[simp] theorem canonicalRawCompletedStageMap_tmul (T : TwoGroupTower B G)
    (p : Ideal A) [p.IsPrime] (R : Type*) [CommRing R]
    [Algebra (Localization.AtPrime p) R] (i : ℕ)
    (r : R) (ap : Localization.AtPrime p)
    (x : T.StageRing (canonicalStageIndex T i)) :
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i+1))
    canonicalRawCompletedStageMap T p R i
        ((r ⊗ₜ[Localization.AtPrime p] (ap ⊗ₜ[A] x) :
          CanonicalRawCompletedStage T p R i))
      = (r ⊗ₜ[Localization.AtPrime p] (ap ⊗ₜ[A] canonicalGlobalStageMap (A := A) T i x) :
          CanonicalRawCompletedStage T p R (i+1)) := by
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i+1))
  simp only [canonicalRawCompletedStageMap, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply]

/-- **The padded successor index equals `i+1` in range.** -/
theorem canonicalStageIndex_succ_eq (T : TwoGroupTower B G) {i : ℕ} (hi : i < T.n) :
    canonicalStageIndex T (i + 1) = i + 1 := by
  rw [canonicalStageIndex_succ_of_lt T hi, canonicalStageIndex_of_lt T hi]

/-- **Composition of two index-congruence maps is the index-congruence of the
composite equality.** -/
theorem stageCongrAlgHom_comp (T : TwoGroupTower B G) {a b c : ℕ} (h1 : a = b) (h2 : b = c) :
    letI := T.stageBaseAlgebra (A := A) a
    letI := T.stageBaseAlgebra (A := A) b
    letI := T.stageBaseAlgebra (A := A) c
    (stageCongrAlgHom (A := A) T h2).comp (stageCongrAlgHom (A := A) T h1)
      = stageCongrAlgHom (A := A) T (h1.trans h2) := by
  subst h1; subst h2; rfl

/-- **The index-congruence map of a reflexivity equality is the identity.** -/
theorem stageCongrAlgHom_rfl (T : TwoGroupTower B G) (a : ℕ) :
    letI := T.stageBaseAlgebra (A := A) a
    stageCongrAlgHom (A := A) T (rfl : a = a) = AlgHom.id A (T.StageRing a) := by
  rfl

/-- **Underlying-element formula for the index-congruence map:** it is the
identity on `B`. -/
@[simp] theorem stageCongrAlgHom_coe (T : TwoGroupTower B G) {a b : ℕ} (h : a = b)
    (x : T.StageRing a) :
    letI := T.stageBaseAlgebra (A := A) a
    letI := T.stageBaseAlgebra (A := A) b
    ((stageCongrAlgHom (A := A) T h x : T.StageRing b) : B) = (x : B) := rfl

/-- **The exact in-range global map equality** (Prompt 1, §1).

For `i < T.n` the padded global transition map `canonicalGlobalStageMap T i`,
transported onto the honest carriers `StageRing i` and `StageRing (i+1)` via the
index-congruence maps, equals the honest adjacent map `T.adjacentAlgHom hi`.
This is the algebra-map equality that fixes every downstream `Algebra` instance
(not merely equality of underlying elements). -/
theorem canonicalGlobalStageMap_of_lt (T : TwoGroupTower B G) {i : ℕ} (hi : i < T.n) :
    letI := T.stageBaseAlgebra (A := A) i
    letI := T.stageBaseAlgebra (A := A) (i + 1)
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
    (stageCongrAlgHom (A := A) T (canonicalStageIndex_succ_eq T hi)).comp
      ((canonicalGlobalStageMap (A := A) T i).comp
        (stageCongrAlgHom (A := A) T (canonicalStageIndex_of_lt T hi).symm))
      = T.adjacentAlgHom hi := by
  letI := T.stageBaseAlgebra (A := A) i
  letI := T.stageBaseAlgebra (A := A) (i + 1)
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
  apply AlgHom.ext
  intro x
  apply Subtype.ext
  simp only [AlgHom.comp_apply, stageCongrAlgHom_coe, canonicalGlobalStageMap_coe]
  rfl

/-- **The padded localized stage** `A_p ⊗_A A_{min i n}` (Prompt 1, §2).

The first base change (along `A → A_p = Localization.AtPrime p`) of the padded
global invariant stage `T.StageRing (canonicalStageIndex T i)`. -/
abbrev CanonicalLocalizedStage (T : TwoGroupTower B G) (p : Ideal A) [p.IsPrime]
    (i : ℕ) : Type _ :=
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  TensorProduct A (Localization.AtPrime p) (T.StageRing (canonicalStageIndex T i))

/-- **The padded localized transition map**
`CanonicalLocalizedStage T p i →ₐ[A_p] CanonicalLocalizedStage T p (i+1)`
(Prompt 1, §2).

The first base change (along `A → A_p`) of the padded global transition map
`canonicalGlobalStageMap T i`. -/
noncomputable def canonicalLocalizedStageMap (T : TwoGroupTower B G) (p : Ideal A)
    [p.IsPrime] (i : ℕ) :
    CanonicalLocalizedStage T p i →ₐ[Localization.AtPrime p]
      CanonicalLocalizedStage T p (i + 1) :=
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
  Algebra.TensorProduct.map
    (AlgHom.id (Localization.AtPrime p) (Localization.AtPrime p))
    (canonicalGlobalStageMap T i)

/-- **Pure-tensor formula for the padded localized transition map.** -/
@[simp] theorem canonicalLocalizedStageMap_tmul (T : TwoGroupTower B G) (p : Ideal A)
    [p.IsPrime] (i : ℕ) (ap : Localization.AtPrime p)
    (x : T.StageRing (canonicalStageIndex T i)) :
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
    canonicalLocalizedStageMap T p i
        ((ap ⊗ₜ[A] x : CanonicalLocalizedStage T p i))
      = (ap ⊗ₜ[A] canonicalGlobalStageMap (A := A) T i x :
          CanonicalLocalizedStage T p (i + 1)) := by
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
  simp only [canonicalLocalizedStageMap, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

/-- **The padded-stage transition algebra** on `A_{min i n} → A_{min (i+1) n}`,
induced by `canonicalGlobalStageMap T i`.  This is the lower-to-upper algebra used
to instantiate the generic simultaneous-base-change module. -/
noncomputable def canonicalGlobalStageAlgebra (T : TwoGroupTower B G) (i : ℕ) :
    Algebra (T.StageRing (canonicalStageIndex T i))
      (T.StageRing (canonicalStageIndex T (i + 1))) :=
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
  (canonicalGlobalStageMap (A := A) T i).toRingHom.toAlgebra

/-- **The `A`-scalar tower** for the padded-stage transition algebra. -/
theorem canonicalGlobalStage_isScalarTower (T : TwoGroupTower B G) (i : ℕ) :
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
    letI := canonicalGlobalStageAlgebra (A := A) T i
    IsScalarTower A (T.StageRing (canonicalStageIndex T i))
      (T.StageRing (canonicalStageIndex T (i + 1))) := by
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
  letI := canonicalGlobalStageAlgebra (A := A) T i
  exact IsScalarTower.of_algebraMap_eq
    (fun a => ((canonicalGlobalStageMap (A := A) T i).commutes a).symm)

/-- **The padded localized transition map is the first generic base change**
(Prompt 1, §3).

With the lower-to-upper algebra `canonicalGlobalStageAlgebra` installed, the
canonical localized transition map `canonicalLocalizedStageMap T p i` is
*definitionally* the generic `simultaneousBaseChangeMap` with `A' = A_p`,
`B₀ = A_{min i n}`, `B₁ = A_{min (i+1) n}`.  Hence the lower-to-upper algebra
structure induced on the localized carriers is the generic
`simultaneousBaseChangeAlgebra`. -/
theorem canonicalLocalizedStageMap_eq_simultaneous (T : TwoGroupTower B G)
    (p : Ideal A) [p.IsPrime] (i : ℕ) :
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
    letI := canonicalGlobalStageAlgebra (A := A) T i
    letI := canonicalGlobalStage_isScalarTower (A := A) T i
    canonicalLocalizedStageMap T p i
      = SimultaneousBaseChange.simultaneousBaseChangeMap
          (A := A) (A' := Localization.AtPrime p)
          (B₀ := T.StageRing (canonicalStageIndex T i))
          (B₁ := T.StageRing (canonicalStageIndex T (i + 1))) := by
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
  letI := canonicalGlobalStageAlgebra (A := A) T i
  letI := canonicalGlobalStage_isScalarTower (A := A) T i
  rfl

end VasiuICM.Conditional
