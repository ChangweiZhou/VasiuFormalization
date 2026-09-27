import RequestProject.Vasiu.StandardModularHeckePrimeToPModel
import RequestProject.Vasiu.StandardModularLevelThreeNoExtensionProperty
import RequestProject.Vasiu.M1Production

/-!
# The source-faithful modular production

Informal source references.

* `Va3_src/Va3_2003.tex`, 3.2.3 1), 2), 6) — the integral canonical model is the
  full prime-to-`p` object; the finite schemes `𝓜/H^p` are its compact-open
  quotients.
* `Va3_src/Va3_2003.tex`, 6.1.2 / `GST_src/ST.tex`, §8.2.3 — the Hodge-cover
  model is the normalization of the base model in the cover generic object.
* `Vasiu_integral_models_streamlined.tex`, §8 — the transfer proposition whose
  carrier is `CorrectedPreabelianTransferData`.

## What this module changes

`M1Production.fixedModularTransferData` builds the modular transfer carrier from

* the fine level-three modular scheme **as if it were Va3's `𝓜`**, and
* the hypothesis `Va3LevelThreeExtensionProperty`,

and `StandardModularLevelThreeNoExtensionProperty.not_va3LevelThreeExtensionProperty`
**refutes** that hypothesis.  That path is therefore vacuous, and this module
records the fact as an explicit production guard
(`isEmpty_va3LevelThreeExtensionProperty`,
`not_nonempty_fixedModularProduction`).

The replacement path takes as its base object the **prime-to-`p`
Hecke-equivariant integral canonical model** `ModularPrimeToPICM`
(`StandardModularHeckePrimeToPModel`), from which

* the base model, its integral-canonical-model property, and its finite-level
  tower are all *derived* (never caller-selected);
* the finite level-three scheme appears only as the compact-open quotient
  `𝓜/H^p(3)` (`levelThree_quotient_iso`);
* the tower indices are actual compact open subgroups of the actual
  prime-to-`p` point group, and one actual transition is proved not to be an
  isomorphism (`heckeModularTransferData_baseTower_isNonconstant`);
* Va3 6.1.2's two deep cover clauses are theorems
  (`StandardModularGenericBoundary`), so no cover input is left;
* **no extension-property hypothesis about any finite level occurs anywhere.**

The endpoints are `heckeModularTransferData` and `heckeModularHonestM1Witness`;
the latter's only remaining arguments are Va3 Lemma 6.2.3's source package and
its nontriviality, exactly as for the older path.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1600000

namespace VasiuICM
namespace StandardModularHeckeProduction

open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics FiniteLevel
open StandardModularIntegralLevelThreeProduction
open StandardModularGenericBoundary StandardModularHeckePrimeToPModel

variable {p : ℕ} {hp : p.Prime}

/-! ## 1. The production guard: the old finite-level input is refuted -/

/-- **Production guard, the (smooth-test-class) extension property of
[Va3, 3.2.3 3)] at a single finite level is unsatisfiable.**

`StandardModularLevelThreeNoExtensionProperty.not_va3LevelThreeExtensionProperty`
shows the fine level-three modular curve has no extension property; hence the
hypothesis consumed by `M1Production.fixedModularTransferData` is an empty
type. -/
theorem isEmpty_va3LevelThreeExtensionProperty (five_le_p : 5 ≤ p)
    (T : ICMGeometry.HealthyRegularTestClass ((basePrime p hp).localRing)) :
    IsEmpty (Va3LevelThreeExtensionProperty p hp T) :=
  ⟨StandardModularLevelThreeNoExtensionProperty.not_va3LevelThreeExtensionProperty
    p hp five_le_p T⟩

/-- **The old production path is vacuous.**

No transfer carrier can be produced by `M1Production.fixedModularTransferData`,
because its extension-property argument cannot be supplied.  This is the precise
sense in which the finite level-three scheme must not be treated as Va3's full
integral canonical model; the negative theorem it rests on is retained, not
deleted. -/
theorem not_nonempty_fixedModularProduction (five_le_p : 5 ≤ p) :
    ¬ Nonempty (Va3LevelThreeExtensionProperty p hp
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass _)) := by
  rintro ⟨hEP⟩
  exact (isEmpty_va3LevelThreeExtensionProperty (hp := hp) five_le_p _).false hEP

/-! ## 2. The source-faithful transfer carrier -/

variable (X : ModularSmoothPrimeToPICM p hp) (five_le_p : 5 ≤ p)

/-- **The modular transfer carrier of the source-faithful production.**

Compared with `M1Production.fixedModularTransferData` its arguments are the
prime-to-`p` Hecke-equivariant integral canonical model `X` and `5 ≤ p`.  In
particular:

* no `Va3LevelThreeExtensionProperty` (or any other finite-level extension
  property) occurs;
* the base model is `X.model`, the **full** prime-to-`p` object, and its
  integral-canonical-model property is `X.heckeBoundary_baseModel_isICM`;
* the finite-level tower is `X.baseTower`, derived from the compact-open system
  of `X`;
* Va3 6.1.2's two cover clauses are the theorems
  `StandardModularGenericBoundary.coverNormalizationMorphism_isVasiuProEtaleCover`
  and `StandardModularGenericBoundary.coverNormalizationModel_isICM`. -/
def heckeModularTransferData :
    CorrectedPreabelianTransferData p hp boundary
      StandardModularGoodEmbedding.rankTwoBoundary
      (boundaryOfGeneric p hp X.genericObject X.genericObject_testClass) :=
  M1Production.modularTransferData
    (boundaryOfGeneric p hp X.genericObject X.genericObject_testClass)
    five_le_p X.model
    (X.heckeBoundary_baseModel_isICM X.model_smooth _ _ _)
    X.baseTower
    (coverNormalizationMorphism_isVasiuProEtaleCover p hp X.genericObject
      X.genericObject_testClass five_le_p X.model (X.heckeBoundary_baseModel_isICM X.model_smooth _ _ _))
    (coverNormalizationModel_isICM p hp X.genericObject
      X.genericObject_testClass five_le_p X.model (X.heckeBoundary_baseModel_isICM X.model_smooth _ _ _) _ _ _)

/-- The all-level cover of this finite-level transfer datum is the identity (iteration 4, T2b). -/
instance heckeModularTransferData_coverAllLevel_proj_isIso :
    IsIso (heckeModularTransferData X five_le_p).coverAllLevel.proj := by
  change IsIso (𝟙 _)
  infer_instance

/-- The old finite-level extension property of the Hecke carrier's base model, from the
carrier's (old) integral-canonical-model input (iteration 4: explicit, no longer a field of the
transfer data). -/
theorem heckeModularTransferData_baseEP :
    (heckeModularTransferData X five_le_p).BaseFiniteLevelEP :=
  (boundaryOfGeneric p hp X.genericObject X.genericObject_testClass).icm_extensionProperty
    (X.heckeBoundary_baseModel_isICM X.model_smooth _ _ _)

/-- The old finite-level extension property of the Hecke carrier's cover model. -/
theorem heckeModularTransferData_coverEP :
    (heckeModularTransferData X five_le_p).CoverFiniteLevelEP :=
  (boundaryOfGeneric p hp X.genericObject X.genericObject_testClass).icm_extensionProperty
    (coverNormalizationModel_isICM p hp X.genericObject
      X.genericObject_testClass five_le_p X.model (X.heckeBoundary_baseModel_isICM X.model_smooth _ _ _) _ _ _)

/-- The base model of the source-faithful carrier is the full prime-to-`p`
model, not a finite-level scheme. -/
theorem heckeModularTransferData_baseModel :
    (heckeModularTransferData X five_le_p).baseModel = X.model := rfl

/-- **The base object of the source-faithful carrier is literally the model of
the strong Hecke-equivariant integral canonical model** of
`HeckeICM.EquivariantIntegralCanonicalModelData`.  The weaker
`IntegralModelScheme` carrier of `CorrectedPreabelianTransferData` is therefore
derived from the strong datum, not independently selectable. -/
theorem heckeModularTransferData_baseModel_carrier :
    (heckeModularTransferData X five_le_p).baseModel.carrier =
      (X.toEquivariantICM X.model_smooth).model := rfl

/-- The finite-level tower of the source-faithful carrier is the compact-open
tower derived from the prime-to-`p` action. -/
theorem heckeModularTransferData_baseTower :
    (heckeModularTransferData X five_le_p).baseTower = X.baseTower := rfl

/-- **The tower of the source-faithful carrier is nonconstant**, by the
prime-to-`p` anti-vacuity witness of `X`: the transition
`𝓜/H^p_fine → 𝓜/H^p(3)` between two actual compact open levels is not an
isomorphism. -/
theorem heckeModularTransferData_baseTower_isNonconstant :
    (heckeModularTransferData X five_le_p).baseTower.IsNonconstant :=
  X.baseTower_isNonconstant

/-- **The fine level-three modular scheme is a compact-open quotient of the
production's base model**, over `Spec O_(v)`: the only role it plays in the
source-faithful path. -/
theorem levelThree_quotient_iso :
    ∃ e : (X.levels X.levelThree).Q ≅ (modularIntegralLevelThreeModel p hp).carrier,
      e.hom ≫ (modularIntegralLevelThreeModel p hp).structureMorphism =
        (X.levels X.levelThree).structMor :=
  ⟨X.levelThreeIso, X.levelThreeIso_over⟩

/-! ## 3. The honest M1 witness of the source-faithful production -/

/-- **The honest M1 witness at the source-faithful modular production.**

Its arguments are Va3 Lemma 6.2.3's source package at the new carrier and the
nontriviality of the resulting transfer; the nonconstancy of the tower is the
theorem above rather than an input, and no extension property of a finite level
is used. -/
def heckeModularHonestM1Witness
    (sourceData :
      Va3EffectiveGaloisComponentDescent.Va3Lemma623SourceData
        (heckeModularTransferData X five_le_p))
    (transfer_nontrivial : sourceData.HasNontrivialTransfer) :
    HonestM1Witness p hp
      (ActualShimuraDatum.ofCorrected (heckeModularTransferData X five_le_p).hodgeCover)
      StandardModularGoodEmbedding.rankTwoBoundary
      (boundaryOfGeneric p hp X.genericObject X.genericObject_testClass) :=
  M1Production.modularHonestM1Witness
    (boundaryOfGeneric p hp X.genericObject X.genericObject_testClass)
    five_le_p X.model
    (X.heckeBoundary_baseModel_isICM X.model_smooth _ _ _)
    X.baseTower
    (coverNormalizationMorphism_isVasiuProEtaleCover p hp X.genericObject
      X.genericObject_testClass five_le_p X.model (X.heckeBoundary_baseModel_isICM X.model_smooth _ _ _))
    (coverNormalizationModel_isICM p hp X.genericObject
      X.genericObject_testClass five_le_p X.model (X.heckeBoundary_baseModel_isICM X.model_smooth _ _ _) _ _ _)
    sourceData
    (heckeModularTransferData_baseTower_isNonconstant X five_le_p)
    transfer_nontrivial

end StandardModularHeckeProduction
end VasiuICM
