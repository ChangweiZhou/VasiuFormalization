import RequestProject.Conditional.CanonicalCompletedAdjacentAction
import RequestProject.Conditional.UnitTwoForward

/-!
# The first (localized) base change of the canonical adjacent action
(new-prompt Round: Prompt 1, §4–§9)

This module performs the **first** of the two clean instantiations of the generic
simultaneous-base-change module `VasiuICM.SimultaneousBaseChange`: base change of
the padded-carrier global adjacent action along `A → A_p = Localization.AtPrime p`.

* `canonicalLocalizedAdjacentAction` (§4) — the base-changed action of the padded
  adjacent quotient on `CanonicalLocalizedStage T p (i+1)` over
  `CanonicalLocalizedStage T p i`, obtained by applying
  `simultaneousBaseChangeAction` to `canonicalPaddedAdjacentAction`.
* `canonicalLocalizedAdjacentAction_tmul` (§5) — pure-tensor formula
  `q (a_p ⊗ x) = a_p ⊗ q(x)`.
* `canonicalLocalizedAdjacentAction_fixes_lower` (§5) — it fixes the image of the
  lower localized stage.
* `canonicalLocalizedAdjacentInvariant` (§7) — the invariant-ring identity
  `C₀ = C₁^Q`, from `isInvariant_simultaneousBaseChange_orderTwo` with the
  order-two card `canonicalAdjacentCardTwo` and the forwarded unit
  `isUnit_two_localization` (§6).
* `canonicalLocalizedAdjacentInjective` (§8) — injectivity of the localized
  transition, from `injective_simultaneousBaseChange_of_flat` and flatness of the
  localization.
* `canonicalLocalizedAdjacentFinite` (§9) — relative module finiteness, from
  `moduleFinite_simultaneousBaseChange` and `canonicalPaddedAdjacent_finite`.

The unit-of-two discipline is source-forward: the caller supplies
`hTwoA : IsUnit (2 : A)` (itself forwarded from `IsUnit (2 : V)` upstream), never
reflected from a completed ring.
-/

namespace VasiuICM.Conditional

open scoped TensorProduct
open VasiuICM.Verified

variable {A B G : Type*} [CommRing A] [CommRing B] [Group G] [Finite G]
  [MulSemiringAction G B] [Algebra A B] [SMulCommClass G A B]

/-- **The first (localized) base change of the canonical adjacent action**
(Prompt 1, §4).

Applies the generic `simultaneousBaseChangeAction` to the padded-carrier action
`canonicalPaddedAdjacentAction T i hi`, with `A' = A_p = Localization.AtPrime p`.
The lower-to-upper algebra on the localized carriers is the generic
`simultaneousBaseChangeAlgebra`, which by `canonicalLocalizedStageMap_eq_simultaneous`
is `canonicalLocalizedStageMap`'s induced algebra. -/
noncomputable def canonicalLocalizedAdjacentAction (T : TwoGroupTower B G) (i : ℕ)
    (hi : i < T.n) (p : Ideal A) [p.IsPrime] :
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
    letI := canonicalGlobalStageAlgebra (A := A) T i
    letI := canonicalGlobalStage_isScalarTower (A := A) T i
    letI := SimultaneousBaseChange.simultaneousBaseChangeAlgebra
      (A := A) (A' := Localization.AtPrime p)
      (B₀ := T.StageRing (canonicalStageIndex T i))
      (B₁ := T.StageRing (canonicalStageIndex T (i + 1)))
    CanonicalAdjacentQuotient T i →*
      (CanonicalLocalizedStage T p (i + 1) ≃ₐ[CanonicalLocalizedStage T p i]
       CanonicalLocalizedStage T p (i + 1)) := by
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
  letI := canonicalGlobalStageAlgebra (A := A) T i
  letI := canonicalGlobalStage_isScalarTower (A := A) T i
  exact SimultaneousBaseChange.simultaneousBaseChangeAction
    (A := A) (A' := Localization.AtPrime p)
    (canonicalPaddedAdjacentAction (A := A) T i hi)

/-- **Pure-tensor formula for the localized adjacent action** (Prompt 1, §5):
`q (a_p ⊗ x) = a_p ⊗ q(x)`. -/
@[simp] theorem canonicalLocalizedAdjacentAction_tmul (T : TwoGroupTower B G) (i : ℕ)
    (hi : i < T.n) (p : Ideal A) [p.IsPrime] (q : CanonicalAdjacentQuotient T i)
    (ap : Localization.AtPrime p) (x : T.StageRing (canonicalStageIndex T (i + 1))) :
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
    letI := canonicalGlobalStageAlgebra (A := A) T i
    letI := canonicalGlobalStage_isScalarTower (A := A) T i
    canonicalLocalizedAdjacentAction T i hi p q (ap ⊗ₜ[A] x)
      = ap ⊗ₜ[A] canonicalPaddedAdjacentAction (A := A) T i hi q x := by
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
  letI := canonicalGlobalStageAlgebra (A := A) T i
  letI := canonicalGlobalStage_isScalarTower (A := A) T i
  exact SimultaneousBaseChange.simultaneousBaseChangeAction_tmul
    (A := A) (A' := Localization.AtPrime p)
    (canonicalPaddedAdjacentAction (A := A) T i hi) q ap x

/-- **The localized adjacent action fixes the lower localized stage** (Prompt 1,
§5). -/
theorem canonicalLocalizedAdjacentAction_fixes_lower (T : TwoGroupTower B G) (i : ℕ)
    (hi : i < T.n) (p : Ideal A) [p.IsPrime] (q : CanonicalAdjacentQuotient T i)
    (y : CanonicalLocalizedStage T p i) :
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
    letI := canonicalGlobalStageAlgebra (A := A) T i
    letI := canonicalGlobalStage_isScalarTower (A := A) T i
    letI := SimultaneousBaseChange.simultaneousBaseChangeAlgebra
      (A := A) (A' := Localization.AtPrime p)
      (B₀ := T.StageRing (canonicalStageIndex T i))
      (B₁ := T.StageRing (canonicalStageIndex T (i + 1)))
    canonicalLocalizedAdjacentAction T i hi p q
        (algebraMap (CanonicalLocalizedStage T p i) (CanonicalLocalizedStage T p (i + 1)) y)
      = algebraMap (CanonicalLocalizedStage T p i) (CanonicalLocalizedStage T p (i + 1)) y := by
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
  letI := canonicalGlobalStageAlgebra (A := A) T i
  letI := canonicalGlobalStage_isScalarTower (A := A) T i
  exact SimultaneousBaseChange.simultaneousBaseChangeAction_fixes_lower
    (A := A) (A' := Localization.AtPrime p)
    (canonicalPaddedAdjacentAction (A := A) T i hi) q y

/-- **The localized adjacent invariant identity** (Prompt 1, §7).

`CanonicalLocalizedStage T p i` is the ring of `Q_i`-invariants of
`CanonicalLocalizedStage T p (i+1)` for the base-changed action.  Reduces to
`isInvariant_simultaneousBaseChange_orderTwo`, with the order-two cardinality
`canonicalAdjacentCardTwo` and the source-forwarded unit
`isUnit_two_localization p hTwoA` (§6). -/
theorem canonicalLocalizedAdjacentInvariant (T : TwoGroupTower B G) (i : ℕ)
    (hi : i < T.n) (p : Ideal A) [p.IsPrime] (hTwoA : IsUnit (2 : A)) :
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
    letI := canonicalGlobalStageAlgebra (A := A) T i
    letI := canonicalGlobalStage_isScalarTower (A := A) T i
    letI := SimultaneousBaseChange.simultaneousBaseChangeAlgebra
      (A := A) (A' := Localization.AtPrime p)
      (B₀ := T.StageRing (canonicalStageIndex T i))
      (B₁ := T.StageRing (canonicalStageIndex T (i + 1)))
    letI : MulSemiringAction (CanonicalAdjacentQuotient T i)
        (CanonicalLocalizedStage T p (i + 1)) :=
      letI := AlgEquiv.applyMulSemiringAction (R := CanonicalLocalizedStage T p i)
        (A₁ := CanonicalLocalizedStage T p (i + 1))
      MulSemiringAction.compHom _ (canonicalLocalizedAdjacentAction T i hi p)
    Algebra.IsInvariant (CanonicalLocalizedStage T p i)
      (CanonicalLocalizedStage T p (i + 1)) (CanonicalAdjacentQuotient T i) := by
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
  letI := canonicalGlobalStageAlgebra (A := A) T i
  letI := canonicalGlobalStage_isScalarTower (A := A) T i
  exact SimultaneousBaseChange.isInvariant_simultaneousBaseChange_orderTwo
    (A := A) (A' := Localization.AtPrime p)
    (canonicalPaddedAdjacentAction (A := A) T i hi)
    (canonicalPaddedAdjacent_isInvariant (A := A) T i hi)
    (canonicalAdjacentCardTwo T i hi)
    (isUnit_two_localization p hTwoA)

/-- **Injectivity of the localized transition map** (Prompt 1, §8).

From `injective_simultaneousBaseChange_of_flat` (flatness of the localization
`A → A_p`) and injectivity of the padded transition
`canonicalPaddedAdjacent_injective`.  Stated for `canonicalLocalizedStageMap`,
which by `canonicalLocalizedStageMap_eq_simultaneous` is the generic base-changed
map. -/
theorem canonicalLocalizedAdjacentInjective (T : TwoGroupTower B G) (i : ℕ)
    (p : Ideal A) [p.IsPrime] :
    Function.Injective (canonicalLocalizedStageMap (A := A) T p i) := by
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
  letI := canonicalGlobalStageAlgebra (A := A) T i
  letI := canonicalGlobalStage_isScalarTower (A := A) T i
  rw [canonicalLocalizedStageMap_eq_simultaneous]
  exact SimultaneousBaseChange.injective_simultaneousBaseChange_of_flat
    (A := A) (A' := Localization.AtPrime p)
    (canonicalPaddedAdjacent_injective (A := A) T i)

set_option synthInstance.maxHeartbeats 1000000 in
/-- **Relative module finiteness of the localized transition** (Prompt 1, §9).

From `moduleFinite_simultaneousBaseChange` and the padded relative finiteness
`canonicalPaddedAdjacent_finite` (whose zero-stage inputs come from `Dquot`). -/
theorem canonicalLocalizedAdjacentFinite (T : TwoGroupTower B G) (i : ℕ)
    (hi : i < T.n) (p : Ideal A) [p.IsPrime]
    [IsNoetherianRing (T.StageRing 0)] [Module.Finite (T.StageRing 0) B] :
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
    letI := canonicalGlobalStageAlgebra (A := A) T i
    letI := canonicalGlobalStage_isScalarTower (A := A) T i
    letI := SimultaneousBaseChange.simultaneousBaseChangeAlgebra
      (A := A) (A' := Localization.AtPrime p)
      (B₀ := T.StageRing (canonicalStageIndex T i))
      (B₁ := T.StageRing (canonicalStageIndex T (i + 1)))
    Module.Finite (CanonicalLocalizedStage T p i) (CanonicalLocalizedStage T p (i + 1)) := by
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
  letI := canonicalGlobalStageAlgebra (A := A) T i
  letI := canonicalGlobalStage_isScalarTower (A := A) T i
  haveI := canonicalPaddedAdjacent_finite (A := A) T i hi
  exact SimultaneousBaseChange.moduleFinite_simultaneousBaseChange
    (A := A) (A' := Localization.AtPrime p)

end VasiuICM.Conditional
