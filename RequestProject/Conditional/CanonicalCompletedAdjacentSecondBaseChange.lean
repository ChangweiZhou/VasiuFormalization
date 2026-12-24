import RequestProject.Conditional.CanonicalLocalizedAdjacentAction

/-!
# The second (completed) base change of the canonical adjacent action
(new-prompt Round: Prompt 2)

This module performs the **second** clean instantiation of the generic
simultaneous-base-change module `VasiuICM.SimultaneousBaseChange`: base change of
the localized adjacent action (Prompt 1) along `A_p → R`, where
`A_p = Localization.AtPrime p` and `R` is the completed base.

The nested carrier is **definitionally**
`CanonicalRawCompletedStage T p R i = TensorProduct A_p R (CanonicalLocalizedStage T p i)`
(§1), and the raw completed transition map is definitionally the generic
`simultaneousBaseChangeMap` for this second base change (§2).  Consequently the
completed action and the three adjacent facts required by
`RawCompletedTwoGroupStageSystem` are, as in Prompt 1, clean instantiations of the
generic exact-carrier theorems.

* `canonicalRawCompletedStage_eq` (§1) — nested-carrier identity (`rfl`).
* `canonicalRawCompletedStageMap_eq_secondSimultaneous` (§2).
* `canonicalCompletedAdjacentAction` (§3), `_tmul`, `_fixes_lower` (§4).
* `canonicalAdjacentInvariant` (§6), `canonicalAdjacentMapInjective` (§7),
  `canonicalAdjacentFinite` (§8).

The unit-of-two is source-forward: `hTwoA : IsUnit (2 : A)` is carried to `R`
along `A → A_p → R` via `isUnit_two_*`, never reflected from `R`.
-/

namespace VasiuICM.Conditional

open scoped TensorProduct
open VasiuICM.Verified

variable {A B G : Type*} [CommRing A] [CommRing B] [Group G] [Finite G]
  [MulSemiringAction G B] [Algebra A B] [SMulCommClass G A B]

section Completed

variable (T : TwoGroupTower B G) (i : ℕ) (p : Ideal A) [p.IsPrime]
  (R : Type*) [CommRing R] [Algebra (Localization.AtPrime p) R]

/-- **Nested-carrier identity** (Prompt 2, §1): the canonical raw completed stage
is the second base change of the localized stage. -/
theorem canonicalRawCompletedStage_eq :
    CanonicalRawCompletedStage T p R i
      = TensorProduct (Localization.AtPrime p) R (CanonicalLocalizedStage T p i) := rfl

/-- **The raw completed transition map is the second generic base change**
(Prompt 2, §2).

With the lower-to-upper algebra on the localized carriers being the generic
`simultaneousBaseChangeAlgebra` (equivalently `canonicalLocalizedStageMap`'s
induced algebra), the canonical raw completed transition map is *definitionally*
the generic `simultaneousBaseChangeMap` with `A' = R`, `B₀ = CanonicalLocalizedStage T p i`,
`B₁ = CanonicalLocalizedStage T p (i+1)`, over base `A_p`. -/
theorem canonicalRawCompletedStageMap_eq_secondSimultaneous :
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
    letI := canonicalGlobalStageAlgebra (A := A) T i
    letI := canonicalGlobalStage_isScalarTower (A := A) T i
    canonicalRawCompletedStageMap T p R i
      = SimultaneousBaseChange.simultaneousBaseChangeMap
          (A := Localization.AtPrime p) (A' := R)
          (B₀ := CanonicalLocalizedStage T p i)
          (B₁ := CanonicalLocalizedStage T p (i + 1)) := by
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
  letI := canonicalGlobalStageAlgebra (A := A) T i
  letI := canonicalGlobalStage_isScalarTower (A := A) T i
  rfl

end Completed

/-- **The second (completed) base change of the canonical adjacent action**
(Prompt 2, §3).

Applies the generic `simultaneousBaseChangeAction` to the localized action
`canonicalLocalizedAdjacentAction T i hi p`, with `A' = R` over base `A_p`. -/
noncomputable def canonicalCompletedAdjacentAction (T : TwoGroupTower B G) (i : ℕ)
    (hi : i < T.n) (p : Ideal A) [p.IsPrime]
    (R : Type*) [CommRing R] [Algebra (Localization.AtPrime p) R] :
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
    letI := canonicalGlobalStageAlgebra (A := A) T i
    letI := canonicalGlobalStage_isScalarTower (A := A) T i
    letI := SimultaneousBaseChange.simultaneousBaseChangeAlgebra
      (A := Localization.AtPrime p) (A' := R)
      (B₀ := CanonicalLocalizedStage T p i) (B₁ := CanonicalLocalizedStage T p (i + 1))
    CanonicalAdjacentQuotient T i →*
      (CanonicalRawCompletedStage T p R (i + 1)
        ≃ₐ[CanonicalRawCompletedStage T p R i] CanonicalRawCompletedStage T p R (i + 1)) := by
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
  letI := canonicalGlobalStageAlgebra (A := A) T i
  letI := canonicalGlobalStage_isScalarTower (A := A) T i
  exact SimultaneousBaseChange.simultaneousBaseChangeAction
    (A := Localization.AtPrime p) (A' := R)
    (canonicalLocalizedAdjacentAction T i hi p)

/-- **Pure-tensor formula for the completed adjacent action** (Prompt 2, §4):
`q (r ⊗ (a_p ⊗ x)) = r ⊗ (a_p ⊗ q(x))` — here the outer `r ⊗ y ↦ r ⊗ q(y)`. -/
@[simp] theorem canonicalCompletedAdjacentAction_tmul (T : TwoGroupTower B G) (i : ℕ)
    (hi : i < T.n) (p : Ideal A) [p.IsPrime]
    (R : Type*) [CommRing R] [Algebra (Localization.AtPrime p) R]
    (q : CanonicalAdjacentQuotient T i) (r : R) (y : CanonicalLocalizedStage T p (i + 1)) :
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
    letI := canonicalGlobalStageAlgebra (A := A) T i
    letI := canonicalGlobalStage_isScalarTower (A := A) T i
    canonicalCompletedAdjacentAction T i hi p R q
        (r ⊗ₜ[Localization.AtPrime p] y)
      = r ⊗ₜ[Localization.AtPrime p] canonicalLocalizedAdjacentAction T i hi p q y := by
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
  letI := canonicalGlobalStageAlgebra (A := A) T i
  letI := canonicalGlobalStage_isScalarTower (A := A) T i
  exact SimultaneousBaseChange.simultaneousBaseChangeAction_tmul
    (A := Localization.AtPrime p) (A' := R)
    (canonicalLocalizedAdjacentAction T i hi p) q r y

/-- **The completed adjacent action fixes the lower completed stage** (Prompt 2,
§4). -/
theorem canonicalCompletedAdjacentAction_fixes_lower (T : TwoGroupTower B G) (i : ℕ)
    (hi : i < T.n) (p : Ideal A) [p.IsPrime]
    (R : Type*) [CommRing R] [Algebra (Localization.AtPrime p) R]
    (q : CanonicalAdjacentQuotient T i) (y : CanonicalRawCompletedStage T p R i) :
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
    letI := canonicalGlobalStageAlgebra (A := A) T i
    letI := canonicalGlobalStage_isScalarTower (A := A) T i
    letI hAlg := SimultaneousBaseChange.simultaneousBaseChangeAlgebra
      (A := Localization.AtPrime p) (A' := R)
      (B₀ := CanonicalLocalizedStage T p i) (B₁ := CanonicalLocalizedStage T p (i + 1))
    canonicalCompletedAdjacentAction T i hi p R q
        -- Lean 4.31: name the algebra structure; instance search gets stuck on it here.
        (@algebraMap (CanonicalRawCompletedStage T p R i)
          (CanonicalRawCompletedStage T p R (i + 1)) _ _ hAlg y)
      = @algebraMap (CanonicalRawCompletedStage T p R i)
          (CanonicalRawCompletedStage T p R (i + 1)) _ _ hAlg y := by
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
  letI := canonicalGlobalStageAlgebra (A := A) T i
  letI := canonicalGlobalStage_isScalarTower (A := A) T i
  exact SimultaneousBaseChange.simultaneousBaseChangeAction_fixes_lower
    (A := Localization.AtPrime p) (A' := R)
    (canonicalLocalizedAdjacentAction T i hi p) q y

/-- **Injectivity of the completed transition map** (Prompt 2, §7).

From `injective_simultaneousBaseChange_of_flat` and the localized injectivity
`canonicalLocalizedAdjacentInjective`; flatness of `A_p → R` is the caller's
`[Module.Flat (Localization.AtPrime p) R]` (from `Dbase.faithfullyFlat`). -/
theorem canonicalAdjacentMapInjective (T : TwoGroupTower B G) (i : ℕ)
    (p : Ideal A) [p.IsPrime]
    (R : Type*) [CommRing R] [Algebra (Localization.AtPrime p) R]
    [Module.Flat (Localization.AtPrime p) R] :
    Function.Injective (canonicalRawCompletedStageMap T p R i) := by
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
  letI := canonicalGlobalStageAlgebra (A := A) T i
  letI := canonicalGlobalStage_isScalarTower (A := A) T i
  letI : Algebra (CanonicalLocalizedStage T p i) (CanonicalLocalizedStage T p (i + 1)) :=
    SimultaneousBaseChange.simultaneousBaseChangeAlgebra
      (A := A) (A' := Localization.AtPrime p)
      (B₀ := T.StageRing (canonicalStageIndex T i))
      (B₁ := T.StageRing (canonicalStageIndex T (i + 1)))
  rw [canonicalRawCompletedStageMap_eq_secondSimultaneous]
  exact SimultaneousBaseChange.injective_simultaneousBaseChange_of_flat
    (A := Localization.AtPrime p) (A' := R)
    (canonicalLocalizedAdjacentInjective T i p)

-- Mathlib Dec 2026: instance search on polynomial rings needs Mathlib default transparency.
set_option synthInstance.maxHeartbeats 4000000 in
/-- **The completed adjacent invariant identity** (Prompt 2, §6).

Reduces to `isInvariant_simultaneousBaseChange_orderTwo` with the localized
invariant `canonicalLocalizedAdjacentInvariant`, the order-two card
`canonicalAdjacentCardTwo`, and the source-forwarded unit
`IsUnit (2 : R)` (obtained from `hTwoA` along `A → A_p → R`). -/
theorem canonicalAdjacentInvariant (T : TwoGroupTower B G) (i : ℕ)
    (hi : i < T.n) (p : Ideal A) [p.IsPrime]
    (R : Type*) [CommRing R] [Algebra (Localization.AtPrime p) R]
    (hTwoA : IsUnit (2 : A)) :
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
    letI := canonicalGlobalStageAlgebra (A := A) T i
    letI := canonicalGlobalStage_isScalarTower (A := A) T i
    letI : Algebra (CanonicalLocalizedStage T p i) (CanonicalLocalizedStage T p (i + 1)) :=
      SimultaneousBaseChange.simultaneousBaseChangeAlgebra
        (A := A) (A' := Localization.AtPrime p)
        (B₀ := T.StageRing (canonicalStageIndex T i))
        (B₁ := T.StageRing (canonicalStageIndex T (i + 1)))
    letI : Algebra (CanonicalRawCompletedStage T p R i)
        (CanonicalRawCompletedStage T p R (i + 1)) :=
      SimultaneousBaseChange.simultaneousBaseChangeAlgebra
        (A := Localization.AtPrime p) (A' := R)
        (B₀ := CanonicalLocalizedStage T p i) (B₁ := CanonicalLocalizedStage T p (i + 1))
    letI : MulSemiringAction (CanonicalRawCompletedStage T p R (i + 1)
        ≃ₐ[CanonicalRawCompletedStage T p R i] CanonicalRawCompletedStage T p R (i + 1))
        (CanonicalRawCompletedStage T p R (i + 1)) :=
      -- Mathlib Dec 2026: `AlgEquiv` carries bare `Add`/`Mul`/`SMul` arguments, so the library
      -- instance `AlgEquiv.applyMulSemiringAction` no longer unifies here; this is the same
      -- application action, written out.
      { smul := fun g x => g x
        one_smul := fun _ => rfl
        mul_smul := fun _ _ _ => rfl
        smul_zero := fun g => map_zero g
        smul_add := fun g => map_add g
        smul_one := fun g => map_one g
        smul_mul := fun g => map_mul g }
    letI : MulSemiringAction (CanonicalAdjacentQuotient T i)
        (CanonicalRawCompletedStage T p R (i + 1)) :=
      MulSemiringAction.compHom _ (canonicalCompletedAdjacentAction T i hi p R)
    Algebra.IsInvariant (CanonicalRawCompletedStage T p R i)
      (CanonicalRawCompletedStage T p R (i + 1)) (CanonicalAdjacentQuotient T i) := by
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
  letI := canonicalGlobalStageAlgebra (A := A) T i
  letI := canonicalGlobalStage_isScalarTower (A := A) T i
  letI : Algebra (CanonicalLocalizedStage T p i) (CanonicalLocalizedStage T p (i + 1)) :=
    SimultaneousBaseChange.simultaneousBaseChangeAlgebra
      (A := A) (A' := Localization.AtPrime p)
      (B₀ := T.StageRing (canonicalStageIndex T i))
      (B₁ := T.StageRing (canonicalStageIndex T (i + 1)))
  letI : IsScalarTower (Localization.AtPrime p) (CanonicalLocalizedStage T p i)
      (CanonicalLocalizedStage T p (i + 1)) :=
    SimultaneousBaseChange.simultaneousBaseChange_isScalarTower
      (A := A) (A' := Localization.AtPrime p)
      (B₀ := T.StageRing (canonicalStageIndex T i))
      (B₁ := T.StageRing (canonicalStageIndex T (i + 1)))
  letI : Algebra (CanonicalRawCompletedStage T p R i)
      (CanonicalRawCompletedStage T p R (i + 1)) :=
    SimultaneousBaseChange.simultaneousBaseChangeAlgebra
      (A := Localization.AtPrime p) (A' := R)
      (B₀ := CanonicalLocalizedStage T p i) (B₁ := CanonicalLocalizedStage T p (i + 1))
  exact SimultaneousBaseChange.isInvariant_simultaneousBaseChange_orderTwo
    (A := Localization.AtPrime p) (A' := R)
    (canonicalLocalizedAdjacentAction T i hi p)
    (canonicalLocalizedAdjacentInvariant T i hi p hTwoA)
    (canonicalAdjacentCardTwo T i hi)
    (isUnit_two_algebraMap (Localization.AtPrime p) (isUnit_two_localization p hTwoA))

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 8000000 in
/-- **Relative module finiteness of the completed transition** (Prompt 2, §8).

From `moduleFinite_simultaneousBaseChange` and the localized relative finiteness
`canonicalLocalizedAdjacentFinite`. -/
theorem canonicalAdjacentFinite (T : TwoGroupTower B G) (i : ℕ)
    (hi : i < T.n) (p : Ideal A) [p.IsPrime]
    (R : Type*) [CommRing R] [Algebra (Localization.AtPrime p) R]
    [IsNoetherianRing (T.StageRing 0)] [Module.Finite (T.StageRing 0) B] :
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
    letI := canonicalGlobalStageAlgebra (A := A) T i
    letI := canonicalGlobalStage_isScalarTower (A := A) T i
    letI : Algebra (CanonicalLocalizedStage T p i) (CanonicalLocalizedStage T p (i + 1)) :=
      SimultaneousBaseChange.simultaneousBaseChangeAlgebra
        (A := A) (A' := Localization.AtPrime p)
        (B₀ := T.StageRing (canonicalStageIndex T i))
        (B₁ := T.StageRing (canonicalStageIndex T (i + 1)))
    letI : Algebra (CanonicalRawCompletedStage T p R i)
        (CanonicalRawCompletedStage T p R (i + 1)) :=
      SimultaneousBaseChange.simultaneousBaseChangeAlgebra
        (A := Localization.AtPrime p) (A' := R)
        (B₀ := CanonicalLocalizedStage T p i) (B₁ := CanonicalLocalizedStage T p (i + 1))
    letI : Module (CanonicalRawCompletedStage T p R i)
        (CanonicalRawCompletedStage T p R (i + 1)) :=
      (SimultaneousBaseChange.simultaneousBaseChangeAlgebra
        (A := Localization.AtPrime p) (A' := R)
        (B₀ := CanonicalLocalizedStage T p i)
        (B₁ := CanonicalLocalizedStage T p (i + 1))).toModule
    Module.Finite (CanonicalRawCompletedStage T p R i)
      (CanonicalRawCompletedStage T p R (i + 1)) := by
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
  letI := canonicalGlobalStageAlgebra (A := A) T i
  letI := canonicalGlobalStage_isScalarTower (A := A) T i
  letI : Algebra (CanonicalLocalizedStage T p i) (CanonicalLocalizedStage T p (i + 1)) :=
    SimultaneousBaseChange.simultaneousBaseChangeAlgebra
      (A := A) (A' := Localization.AtPrime p)
      (B₀ := T.StageRing (canonicalStageIndex T i))
      (B₁ := T.StageRing (canonicalStageIndex T (i + 1)))
  letI : Algebra (CanonicalRawCompletedStage T p R i)
      (CanonicalRawCompletedStage T p R (i + 1)) :=
    SimultaneousBaseChange.simultaneousBaseChangeAlgebra
      (A := Localization.AtPrime p) (A' := R)
      (B₀ := CanonicalLocalizedStage T p i) (B₁ := CanonicalLocalizedStage T p (i + 1))
  letI : Module (CanonicalRawCompletedStage T p R i)
      (CanonicalRawCompletedStage T p R (i + 1)) :=
    (SimultaneousBaseChange.simultaneousBaseChangeAlgebra
      (A := Localization.AtPrime p) (A' := R)
      (B₀ := CanonicalLocalizedStage T p i)
      (B₁ := CanonicalLocalizedStage T p (i + 1))).toModule
  haveI : Module.Finite (CanonicalLocalizedStage T p i) (CanonicalLocalizedStage T p (i + 1)) :=
    canonicalLocalizedAdjacentFinite T i hi p
  exact SimultaneousBaseChange.moduleFinite_simultaneousBaseChange
    (A := Localization.AtPrime p) (A' := R)
    (B₀ := CanonicalLocalizedStage T p i) (B₁ := CanonicalLocalizedStage T p (i + 1))

end VasiuICM.Conditional
