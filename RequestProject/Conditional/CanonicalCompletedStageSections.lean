import RequestProject.Conditional.GlobalCompletedTwoGroupTower
import RequestProject.Conditional.WittLiftToCover

/-!
# Canonical stage sections to the Witt DVR (new-prompt Round: Prompt 2, §2–§3)

This module builds the section maps from the canonical global/localized stages to
the Witt DVR `V`, over the **Witt reduction prime** `z.closedPrime π`.

* `wittBaseAlgebraAV` — the `A`-algebra structure on `V` induced by the Witt
  section `z.mapToDVR : A →ₐ[V] V`.
* `stageToDVRAlgHom : CanonicalGlobalStage T i →ₐ[A] V` (Prompt 2, §2) — the stage
  inclusion into `B` followed by the cover-valued Witt point `w.mapToCoverDVR`;
  its restriction to `A` is `z.mapToDVR` (from `w.restricts`).
* `canonicalLocalizedStageSection :
    A_p ⊗_A (CanonicalGlobalStage T i) →ₐ[A_p] V` (Prompt 2, §3), where
  `A_p = Localization.AtPrime (z.closedPrime π)` — the tensor-product lift of the
  localized base map `z.localMapToDVR` and `stageToDVRAlgHom`, with pure-tensor
  formula `canonicalLocalizedStageSection_tmul`.  Agreement over `A` is the scalar
  tower `A → A_p → V` supplied by `localMapToDVR_comp_localization`.

Note (interface): the eventual raw system localizes at the *contracted chosen
branch prime* `p := (w.chosenPrime π).comap (algebraMap A B)`, which equals
`z.closedPrime π` only propositionally (`CoverWittLiftPointData.liesOver`); the
localized sections here are stated over `z.closedPrime π`, and the transport onto
the tower's `p` (and the outer completed section) is the remaining §4–§6 work
(see `CANONICAL_COMPLETED_STAGE_MAPS_AND_SECTIONS_REPORT.md`).
-/

namespace VasiuICM.Conditional

open scoped TensorProduct
open VasiuICM.Verified

variable {V A B G : Type*}
  [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [CommRing A] [CommRing B]
  [Algebra V A] [Algebra V B] [Algebra A B] [IsScalarTower V A B]
  [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]

/-- **The `A`-algebra structure on `V` induced by the Witt section** `z.mapToDVR`. -/
noncomputable def wittBaseAlgebraAV (z : Open.WittLiftPointData V A) : Algebra A V :=
  z.mapToDVR.toRingHom.toAlgebra

/-- **The stage-to-DVR `A`-algebra map** `CanonicalGlobalStage T i →ₐ[A] V`
(Prompt 2, §2).

Underlying ring hom: `w.mapToCoverDVR ∘ stageIncl`.  `A`-linearity uses
`w.restricts` (`mapToCoverDVR (algebraMap A B a) = z.mapToDVR a`), so its
restriction to `A` is `z.mapToDVR`. -/
noncomputable def stageToDVRAlgHom (z : Open.WittLiftPointData V A)
    (w : CoverWittLiftPointData V A B z) (T : TwoGroupTower B G) (i : ℕ) :
    letI := wittBaseAlgebraAV z
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
    T.StageRing (canonicalStageIndex T i) →ₐ[A] V :=
  letI := wittBaseAlgebraAV z
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  { (w.mapToCoverDVR.toRingHom.comp (T.stageIncl (canonicalStageIndex T i))) with
    commutes' := fun a => by
      show w.mapToCoverDVR (T.stageIncl _ (algebraMap A (T.StageRing _) a)) = z.mapToDVR a
      have : (T.stageIncl (canonicalStageIndex T i))
          (algebraMap A (T.StageRing (canonicalStageIndex T i)) a) = algebraMap A B a := rfl
      rw [this]; simpa using! DFunLike.congr_fun w.restricts a }

omit [IsDomain V] [IsDiscreteValuationRing V] in
@[simp] theorem stageToDVRAlgHom_apply (z : Open.WittLiftPointData V A)
    (w : CoverWittLiftPointData V A B z) (T : TwoGroupTower B G) (i : ℕ)
    (x : T.StageRing (canonicalStageIndex T i)) :
    letI := wittBaseAlgebraAV z
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
    stageToDVRAlgHom z w T i x = w.mapToCoverDVR (T.stageIncl (canonicalStageIndex T i) x) := rfl

/-- **The localized inner-stage section** `A_p ⊗_A (CanonicalGlobalStage T i) →ₐ[A_p] V`
(Prompt 2, §3), over the Witt reduction prime `A_p = Localization.AtPrime
(z.closedPrime π)`.

Constructed by the tensor-product universal property from the localized base map
`z.localMapToDVR π hπ : A_p →ₐ[V] V` and `stageToDVRAlgHom`.  Agreement over `A`
is the scalar tower `A → A_p → V` (`localMapToDVR_comp_localization`). -/
noncomputable def canonicalLocalizedStageSection (z : Open.WittLiftPointData V A)
    (w : CoverWittLiftPointData V A B z) (T : TwoGroupTower B G)
    (π : V) (hπ : Irreducible π) (i : ℕ) :
    letI := z.closedPrime_isPrime π hπ
    letI := wittBaseAlgebraAV z
    letI := (z.localMapToDVR π hπ).toRingHom.toAlgebra
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
    TensorProduct A (Localization.AtPrime (z.closedPrime π))
      (T.StageRing (canonicalStageIndex T i)) →ₐ[Localization.AtPrime (z.closedPrime π)] V := by
  letI := z.closedPrime_isPrime π hπ
  letI := wittBaseAlgebraAV z
  letI : Algebra (Localization.AtPrime (z.closedPrime π)) V :=
    (z.localMapToDVR π hπ).toRingHom.toAlgebra
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  haveI : IsScalarTower A (Localization.AtPrime (z.closedPrime π)) V := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    show z.mapToDVR a = z.localMapToDVR π hπ (algebraMap A _ a)
    rw [z.localMapToDVR_comp_localization]
  exact Algebra.TensorProduct.lift
    (Algebra.ofId (Localization.AtPrime (z.closedPrime π)) V)
    (stageToDVRAlgHom z w T i) (fun _ _ => mul_comm _ _)

/-- **Pure-tensor formula for the localized inner-stage section.** -/
@[simp] theorem canonicalLocalizedStageSection_tmul (z : Open.WittLiftPointData V A)
    (w : CoverWittLiftPointData V A B z) (T : TwoGroupTower B G)
    (π : V) (hπ : Irreducible π) (i : ℕ)
    (ap : letI := z.closedPrime_isPrime π hπ; Localization.AtPrime (z.closedPrime π))
    (x : T.StageRing (canonicalStageIndex T i)) :
    letI := z.closedPrime_isPrime π hπ
    letI := wittBaseAlgebraAV z
    letI := (z.localMapToDVR π hπ).toRingHom.toAlgebra
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
    canonicalLocalizedStageSection z w T π hπ i (ap ⊗ₜ[A] x)
      = z.localMapToDVR π hπ ap * stageToDVRAlgHom z w T i x := by
  letI := z.closedPrime_isPrime π hπ
  letI := wittBaseAlgebraAV z
  letI : Algebra (Localization.AtPrime (z.closedPrime π)) V :=
    (z.localMapToDVR π hπ).toRingHom.toAlgebra
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  haveI : IsScalarTower A (Localization.AtPrime (z.closedPrime π)) V := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    show z.mapToDVR a = z.localMapToDVR π hπ (algebraMap A _ a)
    rw [z.localMapToDVR_comp_localization]
  simp only [canonicalLocalizedStageSection, Algebra.TensorProduct.lift_tmul,
    Algebra.ofId_apply]
  rfl

/-- **The preferred localized inner-stage section over the branch base**
(Prompt 1, §5): `A_p ⊗_A (CanonicalGlobalStage T i) →ₐ[A_p] V` with
`A_p = Localization.AtPrime (w.basePrime π)`, the *contracted chosen branch
prime*.  Constructed directly from `w.baseLocalMapToDVR π hπ : A_p →ₐ[V] V` and
`stageToDVRAlgHom`, avoiding `HEq` transport.  Agreement over `A` is the scalar
tower `A → A_p → V` from `baseLocalMapToDVR_comp_localization`. -/
noncomputable def canonicalLocalizedStageSectionAtBranch (z : Open.WittLiftPointData V A)
    (w : CoverWittLiftPointData V A B z) (T : TwoGroupTower B G)
    (π : V) (hπ : Irreducible π) (i : ℕ) :
    letI := w.basePrime_isPrime π hπ
    letI := wittBaseAlgebraAV z
    letI := (w.baseLocalMapToDVR π hπ).toRingHom.toAlgebra
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
    TensorProduct A (Localization.AtPrime (w.basePrime π))
      (T.StageRing (canonicalStageIndex T i)) →ₐ[Localization.AtPrime (w.basePrime π)] V := by
  letI := w.basePrime_isPrime π hπ
  letI := wittBaseAlgebraAV z
  letI : Algebra (Localization.AtPrime (w.basePrime π)) V :=
    (w.baseLocalMapToDVR π hπ).toRingHom.toAlgebra
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  haveI : IsScalarTower A (Localization.AtPrime (w.basePrime π)) V := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    show z.mapToDVR a = w.baseLocalMapToDVR π hπ (algebraMap A _ a)
    rw [w.baseLocalMapToDVR_comp_localization]
  exact Algebra.TensorProduct.lift
    (Algebra.ofId (Localization.AtPrime (w.basePrime π)) V)
    (stageToDVRAlgHom z w T i) (fun _ _ => mul_comm _ _)

/-- **Pure-tensor formula for the branch-base localized inner-stage section.** -/
@[simp] theorem canonicalLocalizedStageSectionAtBranch_tmul (z : Open.WittLiftPointData V A)
    (w : CoverWittLiftPointData V A B z) (T : TwoGroupTower B G)
    (π : V) (hπ : Irreducible π) (i : ℕ)
    (ap : letI := w.basePrime_isPrime π hπ; Localization.AtPrime (w.basePrime π))
    (x : T.StageRing (canonicalStageIndex T i)) :
    letI := w.basePrime_isPrime π hπ
    letI := wittBaseAlgebraAV z
    letI := (w.baseLocalMapToDVR π hπ).toRingHom.toAlgebra
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
    canonicalLocalizedStageSectionAtBranch z w T π hπ i (ap ⊗ₜ[A] x)
      = w.baseLocalMapToDVR π hπ ap * stageToDVRAlgHom z w T i x := by
  letI := w.basePrime_isPrime π hπ
  letI := wittBaseAlgebraAV z
  letI : Algebra (Localization.AtPrime (w.basePrime π)) V :=
    (w.baseLocalMapToDVR π hπ).toRingHom.toAlgebra
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  haveI : IsScalarTower A (Localization.AtPrime (w.basePrime π)) V := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    show z.mapToDVR a = w.baseLocalMapToDVR π hπ (algebraMap A _ a)
    rw [w.baseLocalMapToDVR_comp_localization]
  simp only [canonicalLocalizedStageSectionAtBranch, Algebra.TensorProduct.lift_tmul,
    Algebra.ofId_apply]
  rfl

omit [IsDomain V] [IsDiscreteValuationRing V] in
/-- **`stageToDVRAlgHom` is stable under the padded global transition map**
(auxiliary for Prompt 1, §8).  Both sides equal `w.mapToCoverDVR ↑x`, since the
global transition map is the identity on underlying elements of `B`
(`canonicalGlobalStageMap_coe`) and the stage inclusion is the subring coercion. -/
theorem stageToDVRAlgHom_canonicalGlobalStageMap (z : Open.WittLiftPointData V A)
    (w : CoverWittLiftPointData V A B z) (T : TwoGroupTower B G) (i : ℕ)
    (x : T.StageRing (canonicalStageIndex T i)) :
    letI := wittBaseAlgebraAV z
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i+1))
    stageToDVRAlgHom z w T (i+1) (canonicalGlobalStageMap (A := A) T i x)
      = stageToDVRAlgHom z w T i x := by
  letI := wittBaseAlgebraAV z
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i+1))
  rw [stageToDVRAlgHom_apply, stageToDVRAlgHom_apply]
  show w.mapToCoverDVR ((canonicalGlobalStageMap (A := A) T i x : B))
    = w.mapToCoverDVR (x : B)
  rw [canonicalGlobalStageMap_coe]

section Completed

variable {R : Type*} [CommRing R]

/-- **The completed evaluation over the localized branch base** (Prompt 1, §6):
`R →ₐ[A_p] V` with `A_p = Localization.AtPrime (w.basePrime π)`.  Its underlying
ring hom is `Dbase.evaluation`; `A_p`-linearity is `Dbase.compatibility`
(`evaluation ∘ baseMap = localizedSection`) rewritten by `hRestricts`
(`localizedSection = baseLocalMapToDVR`).  Injectivity of `Dbase.evaluation` is
not assumed. -/
noncomputable def completedEvaluationOverLocalizedBase (z : Open.WittLiftPointData V A)
    (w : CoverWittLiftPointData V A B z) (π : V) (hπ : Irreducible π)
    (Dbase : letI := w.basePrime_isPrime π hπ;
      GSTCompletedLocalBaseData (Localization.AtPrime (w.basePrime π)) R V)
    (hRestricts : letI := w.basePrime_isPrime π hπ;
      Dbase.localizedSection = (w.baseLocalMapToDVR π hπ).toRingHom) :
    letI := w.basePrime_isPrime π hπ
    letI := Dbase.baseMap.toAlgebra
    letI := (w.baseLocalMapToDVR π hπ).toRingHom.toAlgebra
    letI := Dbase.evaluation.toAlgebra
    R →ₐ[Localization.AtPrime (w.basePrime π)] V := by
  letI := w.basePrime_isPrime π hπ
  letI : Algebra (Localization.AtPrime (w.basePrime π)) R := Dbase.baseMap.toAlgebra
  letI : Algebra (Localization.AtPrime (w.basePrime π)) V :=
    (w.baseLocalMapToDVR π hπ).toRingHom.toAlgebra
  letI : Algebra R V := Dbase.evaluation.toAlgebra
  exact
    { Dbase.evaluation with
      commutes' := fun ap => by
        show Dbase.evaluation (Dbase.baseMap ap) = w.baseLocalMapToDVR π hπ ap
        have hc := Dbase.compatibility
        rw [hRestricts] at hc
        exact DFunLike.congr_fun hc ap }

/-- **The canonical completed stage section** (Prompt 1, §7):
`CanonicalRawCompletedStage T (w.basePrime π) R i →ₐ[R] V`, built by the outer
tensor-product universal property (over `A_p`, base `R`) from the `R`-algebra
structure on `V` (`Dbase.evaluation.toAlgebra`) and the branch-base localized
stage section `canonicalLocalizedStageSectionAtBranch`.  The scalar tower
`A_p → R → V` needed for the lift is `Dbase.compatibility` rewritten by
`hRestricts`. -/
noncomputable def canonicalCompletedStageSection (z : Open.WittLiftPointData V A)
    (w : CoverWittLiftPointData V A B z) (T : TwoGroupTower B G) (π : V) (hπ : Irreducible π)
    (Dbase : letI := w.basePrime_isPrime π hπ;
      GSTCompletedLocalBaseData (Localization.AtPrime (w.basePrime π)) R V)
    (hRestricts : letI := w.basePrime_isPrime π hπ;
      Dbase.localizedSection = (w.baseLocalMapToDVR π hπ).toRingHom) (i : ℕ) :
    letI := w.basePrime_isPrime π hπ
    letI := Dbase.baseMap.toAlgebra
    letI := Dbase.evaluation.toAlgebra
    CanonicalRawCompletedStage T (w.basePrime π) R i →ₐ[R] V := by
  letI := w.basePrime_isPrime π hπ
  letI : Algebra (Localization.AtPrime (w.basePrime π)) R := Dbase.baseMap.toAlgebra
  letI : Algebra (Localization.AtPrime (w.basePrime π)) V :=
    (w.baseLocalMapToDVR π hπ).toRingHom.toAlgebra
  letI : Algebra R V := Dbase.evaluation.toAlgebra
  letI := wittBaseAlgebraAV z
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  haveI : IsScalarTower (Localization.AtPrime (w.basePrime π)) R V := by
    apply IsScalarTower.of_algebraMap_eq
    intro ap
    show w.baseLocalMapToDVR π hπ ap = Dbase.evaluation (Dbase.baseMap ap)
    have hc := Dbase.compatibility
    rw [hRestricts] at hc
    exact (DFunLike.congr_fun hc ap).symm
  exact Algebra.TensorProduct.lift (Algebra.ofId R V)
    (canonicalLocalizedStageSectionAtBranch z w T π hπ i) (fun _ _ => mul_comm _ _)

/-- **Pure-tensor formula for the canonical completed stage section** (Prompt 1, §7). -/
@[simp] theorem canonicalCompletedStageSection_tmul (z : Open.WittLiftPointData V A)
    (w : CoverWittLiftPointData V A B z) (T : TwoGroupTower B G) (π : V) (hπ : Irreducible π)
    (Dbase : letI := w.basePrime_isPrime π hπ;
      GSTCompletedLocalBaseData (Localization.AtPrime (w.basePrime π)) R V)
    (hRestricts : letI := w.basePrime_isPrime π hπ;
      Dbase.localizedSection = (w.baseLocalMapToDVR π hπ).toRingHom) (i : ℕ)
    (r : R) (ap : letI := w.basePrime_isPrime π hπ; Localization.AtPrime (w.basePrime π))
    (x : T.StageRing (canonicalStageIndex T i)) :
    letI := w.basePrime_isPrime π hπ
    letI := Dbase.baseMap.toAlgebra
    letI := Dbase.evaluation.toAlgebra
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
    canonicalCompletedStageSection z w T π hπ Dbase hRestricts i
        ((r ⊗ₜ[Localization.AtPrime (w.basePrime π)] (ap ⊗ₜ[A] x) :
          CanonicalRawCompletedStage T (w.basePrime π) R i))
      = Dbase.evaluation r *
          (w.baseLocalMapToDVR π hπ ap * stageToDVRAlgHom z w T i x) := by
  letI := w.basePrime_isPrime π hπ
  letI : Algebra (Localization.AtPrime (w.basePrime π)) R := Dbase.baseMap.toAlgebra
  letI : Algebra (Localization.AtPrime (w.basePrime π)) V :=
    (w.baseLocalMapToDVR π hπ).toRingHom.toAlgebra
  letI : Algebra R V := Dbase.evaluation.toAlgebra
  letI := wittBaseAlgebraAV z
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  haveI : IsScalarTower (Localization.AtPrime (w.basePrime π)) R V := by
    apply IsScalarTower.of_algebraMap_eq
    intro ap'
    show w.baseLocalMapToDVR π hπ ap' = Dbase.evaluation (Dbase.baseMap ap')
    have hc := Dbase.compatibility
    rw [hRestricts] at hc
    exact (DFunLike.congr_fun hc ap').symm
  simp only [canonicalCompletedStageSection, Algebra.TensorProduct.lift_tmul,
    Algebra.ofId_apply, canonicalLocalizedStageSectionAtBranch_tmul]
  rfl

/-- **The completed stage section on the base factor** (Prompt 1, §7). -/
theorem canonicalCompletedStageSection_base (z : Open.WittLiftPointData V A)
    (w : CoverWittLiftPointData V A B z) (T : TwoGroupTower B G) (π : V) (hπ : Irreducible π)
    (Dbase : letI := w.basePrime_isPrime π hπ;
      GSTCompletedLocalBaseData (Localization.AtPrime (w.basePrime π)) R V)
    (hRestricts : letI := w.basePrime_isPrime π hπ;
      Dbase.localizedSection = (w.baseLocalMapToDVR π hπ).toRingHom) (i : ℕ) (r : R) :
    letI := w.basePrime_isPrime π hπ
    letI := Dbase.baseMap.toAlgebra
    letI := Dbase.evaluation.toAlgebra
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
    canonicalCompletedStageSection z w T π hπ Dbase hRestricts i
        ((r ⊗ₜ[Localization.AtPrime (w.basePrime π)] (1 ⊗ₜ[A] (1 : T.StageRing (canonicalStageIndex T i)))) :
          CanonicalRawCompletedStage T (w.basePrime π) R i)
      = Dbase.evaluation r := by
  letI := w.basePrime_isPrime π hπ
  letI := Dbase.baseMap.toAlgebra
  letI := Dbase.evaluation.toAlgebra
  letI := wittBaseAlgebraAV z
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  rw [canonicalCompletedStageSection_tmul]
  simp

/-- **The completed stage section on the stage factor** (Prompt 1, §7). -/
theorem canonicalCompletedStageSection_stage (z : Open.WittLiftPointData V A)
    (w : CoverWittLiftPointData V A B z) (T : TwoGroupTower B G) (π : V) (hπ : Irreducible π)
    (Dbase : letI := w.basePrime_isPrime π hπ;
      GSTCompletedLocalBaseData (Localization.AtPrime (w.basePrime π)) R V)
    (hRestricts : letI := w.basePrime_isPrime π hπ;
      Dbase.localizedSection = (w.baseLocalMapToDVR π hπ).toRingHom) (i : ℕ)
    (x : T.StageRing (canonicalStageIndex T i)) :
    letI := w.basePrime_isPrime π hπ
    letI := Dbase.baseMap.toAlgebra
    letI := Dbase.evaluation.toAlgebra
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
    canonicalCompletedStageSection z w T π hπ Dbase hRestricts i
        (((1 : R) ⊗ₜ[Localization.AtPrime (w.basePrime π)] ((1 : Localization.AtPrime (w.basePrime π)) ⊗ₜ[A] x)) :
          CanonicalRawCompletedStage T (w.basePrime π) R i)
      = stageToDVRAlgHom z w T i x := by
  letI := w.basePrime_isPrime π hπ
  letI := Dbase.baseMap.toAlgebra
  letI := Dbase.evaluation.toAlgebra
  letI := wittBaseAlgebraAV z
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  rw [canonicalCompletedStageSection_tmul]
  simp

/-- **Transition compatibility of the canonical completed stage sections**
(Prompt 1, §8): the section at stage `i+1` precomposed with the raw completed
transition map equals the section at stage `i`.  Proved by tensor extensionality
using the pure-tensor formulas; the stage part reduces to
`stageToDVRAlgHom_canonicalGlobalStageMap` (unifying `i < T.n` and `i ≥ T.n`). -/
theorem canonicalCompletedStageSection_compatible (z : Open.WittLiftPointData V A)
    (w : CoverWittLiftPointData V A B z) (T : TwoGroupTower B G) (π : V) (hπ : Irreducible π)
    (Dbase : letI := w.basePrime_isPrime π hπ;
      GSTCompletedLocalBaseData (Localization.AtPrime (w.basePrime π)) R V)
    (hRestricts : letI := w.basePrime_isPrime π hπ;
      Dbase.localizedSection = (w.baseLocalMapToDVR π hπ).toRingHom) (i : ℕ) :
    letI := w.basePrime_isPrime π hπ
    letI := Dbase.baseMap.toAlgebra
    letI := Dbase.evaluation.toAlgebra
    (canonicalCompletedStageSection z w T π hπ Dbase hRestricts (i+1)).comp
        (canonicalRawCompletedStageMap T (w.basePrime π) R i)
      = canonicalCompletedStageSection z w T π hπ Dbase hRestricts i := by
  letI := w.basePrime_isPrime π hπ
  letI := Dbase.baseMap.toAlgebra
  letI := Dbase.evaluation.toAlgebra
  letI := wittBaseAlgebraAV z
  letI : Algebra (Localization.AtPrime (w.basePrime π)) V :=
    (w.baseLocalMapToDVR π hπ).toRingHom.toAlgebra
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i+1))
  haveI : IsScalarTower (Localization.AtPrime (w.basePrime π)) R V := by
    apply IsScalarTower.of_algebraMap_eq
    intro ap
    show w.baseLocalMapToDVR π hπ ap = Dbase.evaluation (Dbase.baseMap ap)
    have hc := Dbase.compatibility
    rw [hRestricts] at hc
    exact (DFunLike.congr_fun hc ap).symm
  apply Algebra.TensorProduct.ext'
  intro r y
  induction y using TensorProduct.induction_on with
  | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
  | tmul ap x =>
      rw [AlgHom.comp_apply, canonicalRawCompletedStageMap_tmul,
        canonicalCompletedStageSection_tmul, canonicalCompletedStageSection_tmul,
        stageToDVRAlgHom_canonicalGlobalStageMap]
  | add a b ha hb =>
      rw [TensorProduct.tmul_add, map_add, map_add, ha, hb]

end Completed

end VasiuICM.Conditional
