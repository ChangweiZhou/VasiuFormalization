import RequestProject.Concrete.AffineNormalization
import RequestProject.Conditional.SchemeNormalization

/-!
# Audit guards for the actual normalization of arithmetic models

This module contains **no mathematics**.  It fails to elaborate — and therefore
fails `lake build` — if the normalization infrastructure of

* `RequestProject/Concrete/AffineNormalization.lean` and
* `RequestProject/Conditional/SchemeNormalization.lean`

regresses to a placeholder.  Concretely it checks that

1. the affine normalization is really built from Mathlib's `integralClosure`,
   not from an opaque carrier;
2. its `Spec` and its normalization morphism are really Mathlib's `Spec` and
   `Spec.map`;
3. the scheme-level normalization datum carries only the *model*, the *generic
   object* and the morphism between them — the normalization scheme and the
   normalization morphism must remain **definitions**, never structure fields;
4. those definitions are really Mathlib's relative normalization
   (`AlgebraicGeometry.Scheme.Hom.normalization` / `fromNormalization`);
5. `IsNormalizationOfIn` is a *defined* predicate referring to the actual
   constructed normalization morphism, and is not `True` in disguise;
6. the only remaining source clause, `FiniteNormalizationTheorem`, stays
   indexed by the actual morphism `ν` and stays stated with Mathlib's actual
   `IsFinite`;
7. the load-bearing theorems (generic fibre, localization compatibility,
   universal property, affine comparison, nonvacuity witnesses) are all still
   present.
-/

open Lean Elab Command Meta

namespace VasiuICM.NormalizationGuards

run_cmd liftTermElabM do
  let env ← getEnv
  -- 1. the affine normalization is an actual `integralClosure`
  match env.find? `VasiuICM.AffineNormalization.ringNormalizationIn with
  | none => throwError "normalization regression: \
      `VasiuICM.AffineNormalization.ringNormalizationIn` is missing"
  | some info =>
    let some val := (info.value? (allowOpaque := true))
      | throwError "normalization regression: `ringNormalizationIn` has no value, so it \
          is no longer an actual construction"
    unless val.getUsedConstants.contains `integralClosure do
      throwError "normalization regression: `ringNormalizationIn` no longer unfolds to \
        Mathlib's `integralClosure`; the affine normalization must stay an actual \
        integral closure, not an opaque carrier"
  -- 2. actual `Spec` and actual normalization morphism
  for (declName, needed) in
      [(`VasiuICM.AffineNormalization.specNormalizationIn, `AlgebraicGeometry.Spec),
       (`VasiuICM.AffineNormalization.normalizationMorphism, `AlgebraicGeometry.Spec.map)] do
    match env.find? declName with
    | none => throwError "normalization regression: `{declName}` is missing"
    | some info =>
      let some val := (info.value? (allowOpaque := true))
        | throwError "normalization regression: `{declName}` has no value"
      unless val.getUsedConstants.contains needed do
        throwError "normalization regression: `{declName}` no longer uses `{needed}`, so \
          it is no longer an actual scheme / actual morphism of schemes"
  -- 3. the scheme-level datum must not carry the normalization as a field
  let dataName := `VasiuICM.SchemeNormalization.SchemeNormalizationData
  unless env.contains dataName do
    throwError "normalization regression: `{dataName}` is missing"
  let fields := getStructureFields env dataName
  for bad in [`normalization, `nu, `normalizationMorphism, `toNormalization,
      `IsNormalization, `IsNormalizationOfIn, `IsNormalizationOf, `Normalization,
      `IsFiniteNormalization, `isNormalization] do
    if fields.contains bad then
      throwError "normalization regression: `{bad}` has been reintroduced as a field of \
        `SchemeNormalizationData`.  The normalization scheme and the normalization \
        morphism must remain definitions built from the model and the generic object."
  for (fieldName, needed) in
      [(`model, `AlgebraicGeometry.Scheme), (`generic, `AlgebraicGeometry.Scheme),
       (`genericToModel, `AlgebraicGeometry.Scheme)] do
    match env.find? (dataName ++ fieldName) with
    | none => throwError "normalization regression: the field `{fieldName}` of \
        `SchemeNormalizationData` does not exist"
    | some info =>
      unless info.type.getUsedConstants.contains needed do
        throwError "normalization regression: the field `{fieldName}` no longer mentions \
          `{needed}`, so the datum is no longer indexed by actual schemes"
  -- 4. the normalization and its morphism are Mathlib's relative normalization
  for (declName, needed) in
      [(`VasiuICM.SchemeNormalization.SchemeNormalizationData.normalization,
        `AlgebraicGeometry.Scheme.Hom.normalization),
       (`VasiuICM.SchemeNormalization.SchemeNormalizationData.nu,
        `AlgebraicGeometry.Scheme.Hom.fromNormalization),
       (`VasiuICM.SchemeNormalization.SchemeNormalizationData.toNormalization,
        `AlgebraicGeometry.Scheme.Hom.toNormalization)] do
    match env.find? declName with
    | none => throwError "normalization regression: `{declName}` is missing"
    | some info =>
      let some val := (info.value? (allowOpaque := true))
        | throwError "normalization regression: `{declName}` has no value, so it is a \
            postulate rather than a construction"
      unless val.getUsedConstants.contains needed do
        throwError "normalization regression: `{declName}` no longer unfolds to `{needed}`"
  -- 5. `IsNormalizationOfIn` is defined, indexed by the actual morphism, and not `True`
  match env.find? `VasiuICM.SchemeNormalization.IsNormalizationOfIn with
  | none => throwError "normalization regression: `IsNormalizationOfIn` is missing"
  | some info =>
    let some val := (info.value? (allowOpaque := true))
      | throwError "normalization regression: `IsNormalizationOfIn` has no value; it must \
          be an actual definition, not an external field"
    let used := val.getUsedConstants
    if used.contains `True then
      throwError "normalization anti-vacuity regression: `IsNormalizationOfIn` mentions \
        `True`"
    unless used.contains `AlgebraicGeometry.Scheme.Hom.fromNormalization do
      throwError "normalization regression: `IsNormalizationOfIn` no longer refers to the \
        actual constructed normalization morphism"
  -- 6. the remaining source clause stays indexed by `ν` and uses Mathlib's `IsFinite`
  match env.find? (`VasiuICM.SchemeNormalization.FiniteNormalizationTheorem ++ `nu_isFinite) with
  | none => throwError "normalization regression: the finiteness boundary field \
      `FiniteNormalizationTheorem.nu_isFinite` is missing"
  | some info =>
    let used := info.type.getUsedConstants
    unless used.contains `AlgebraicGeometry.IsFinite do
      throwError "normalization regression: the finiteness boundary no longer uses \
        Mathlib's actual `AlgebraicGeometry.IsFinite`"
    unless used.contains `VasiuICM.SchemeNormalization.SchemeNormalizationData.nu do
      throwError "normalization regression: the finiteness boundary is no longer indexed \
        by the actual normalization morphism `ν`"
  -- 7. the load-bearing theorems are present
  for needed in
      [`VasiuICM.AffineNormalization.ringNormalizationIn_universal,
       `VasiuICM.AffineNormalization.ringNormalizationIn_idem,
       `VasiuICM.AffineNormalization.normalizationMorphism_isIntegralHom,
       `VasiuICM.AffineNormalization.isFractionRing_ringNormalizationIn,
       `VasiuICM.AffineNormalization.isIntegrallyClosed_ringNormalizationIn,
       `VasiuICM.AffineNormalization.isLocalization_ringNormalizationIn,
       `VasiuICM.AffineNormalization.isLocalization_away_ringNormalizationIn,
       `VasiuICM.AffineNormalization.congrRingEquiv,
       `VasiuICM.AffineNormalization.ringNormalizationIn_int_rat,
       `VasiuICM.AffineNormalization.ringNormalizationIn_prodRat_ne_bot,
       `VasiuICM.SchemeNormalization.SchemeNormalizationData.toNormalization_nu,
       `VasiuICM.SchemeNormalization.SchemeNormalizationData.nu_isIntegralHom,
       `VasiuICM.SchemeNormalization.SchemeNormalizationData.desc,
       `VasiuICM.SchemeNormalization.SchemeNormalizationData.desc_unique,
       `VasiuICM.SchemeNormalization.SchemeNormalizationData.chartIso,
       `VasiuICM.SchemeNormalization.affineNormalizationIso,
       `VasiuICM.SchemeNormalization.affineNormalizationIso_hom_normalizationMorphism,
       `VasiuICM.SchemeNormalization.normalization_smoothBaseChange,
       `VasiuICM.SchemeNormalization.finiteNormalizationTheorem_numberField,
       `VasiuICM.SchemeNormalization.isNormalizationOfIn_normalizationMorphism,
       `VasiuICM.SchemeNormalization.not_isNormalizationOfIn_specRatToSpecInt] do
    unless env.contains needed do
      throwError "normalization regression: `{needed}` is missing"
  logInfo "normalization guard: the affine normalization is an actual `integralClosure` \
    with an actual `Spec` and an actual integral normalization morphism; the scheme-level \
    normalization and its morphism are definitions built from Mathlib's relative \
    normalization; `IsNormalizationOfIn` is a defined, restrictive predicate indexed by \
    the actual morphism; and the finiteness clause remains stated in the generic library, \
    indexed by `ν` (it is proved on the arithmetic pathway, see \
    `RequestProject/Conditional/ArithmeticSchemeNormalizationFinite.lean`)"

end VasiuICM.NormalizationGuards
