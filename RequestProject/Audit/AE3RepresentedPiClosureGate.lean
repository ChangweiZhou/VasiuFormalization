import RequestProject.Audit.EnvironmentGates
import RequestProject.Conditional.AE3RepresentedPiClosure

/-!
# Focused gate for the fully represented pi-localized closure

This environment-level regression guard pins the field-free represented path:
the integral ambient is the actual represented general linear group, its
generic comparison is constructed from the two scalar-extension equivalences,
and only flatness of the integral contracted quotient remains external to the
final flat-closure constructor.
-/

open Lean Elab Command Meta Moonenv

namespace Moonenv.FocusedAE3RepresentedPiClosure

private partial def countConst (target : Name) : Expr -> Nat
  | .const n _ => if n == target then 1 else 0
  | .app f a => countConst target f + countConst target a
  | .lam _ t b _ => countConst target t + countConst target b
  | .forallE _ t b _ => countConst target t + countConst target b
  | .letE _ t v b _ =>
      countConst target t + countConst target v + countConst target b
  | .mdata _ b => countConst target b
  | .proj n _ b => (if n == target then 1 else 0) + countConst target b
  | _ => 0

run_cmd liftTermElabM do
  let env <- getEnv
  for needed in
      [`VasiuICM.AE3RepresentedPiClosure.integralAmbient,
       `VasiuICM.AE3RepresentedPiClosure.ambientGenericEquiv,
       `VasiuICM.AE3RepresentedPiClosure.genericIdeal,
       `VasiuICM.AE3RepresentedPiClosure.closureInput,
       `VasiuICM.AE3RepresentedPiClosure.schematicClosureIdeal,
       `VasiuICM.AE3RepresentedPiClosure.closureInput_genericFibre,
       `VasiuICM.AE3RepresentedPiClosure.HasHopfClosure,
       `VasiuICM.AE3RepresentedPiClosure.closedSubgroup,
       `VasiuICM.AE3RepresentedPiClosure.H0PrimeFlat,
       `VasiuICM.AE3RepresentedPiClosure.H0PrimeFlat_of_smooth,
       `VasiuICM.AE3RepresentedPiClosure.genericQuotientEquiv,
       `VasiuICM.AE3RepresentedPiClosure.genericFibreFlat_of_H0PrimeFlat,
       `VasiuICM.AE3RepresentedPiClosure.flatClosureDataOfH0PrimeFlat] do
    unless env.contains needed do
      throwError "focused represented-pi-closure regression: `{needed}` is missing"

run_cmd liftTermElabM do
  let env <- getEnv
  let mod := `RequestProject.Conditional.AE3RepresentedPiClosure
  for n in declsInModule env mod do
    if isStructure env n then
      throwError "focused represented-pi-closure regression: `{n}` is a supplied \
        structure; the represented closure module must remain field-free"
    let some info := env.find? n | continue
    let mut used := constsOf info.type
    if let some val := (info.value? (allowOpaque := true)) then
      used := used.union (constsOf val)
    if used.contains `VasiuICM.AE3ConstructedPiClosureData ||
        used.contains `VasiuICM.VasiuAE3ActualSourceData then
      throwError "focused represented-pi-closure regression: `{n}` depends on the \
        legacy supplied-ambient adapter"
  match env.getProjectionFnInfo?
      `VasiuICM.AE3RepresentedPiClosure.ambientGenericEquiv with
  | some _ =>
      throwError "focused represented-pi-closure regression: the ambient comparison \
        became a supplied structure field"
  | none => pure ()

run_cmd liftTermElabM do
  let env <- getEnv
  let some ambientVal :=
      (env.find? `VasiuICM.AE3RepresentedPiClosure.integralAmbient).bind
        (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused represented-pi-closure regression: integral ambient became opaque"
  unless (constsOf ambientVal).contains
      `VasiuICM.GeneralLinearCoordinate.affineGroup do
    throwError "focused represented-pi-closure regression: integral ambient is no longer \
      the actual represented `GeneralLinearCoordinate.affineGroup`"

  let some comparisonVal :=
      (env.find? `VasiuICM.AE3RepresentedPiClosure.ambientGenericEquiv).bind
        (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused represented-pi-closure regression: ambient comparison became opaque"
  let comparisonUsed := constsOf comparisonVal
  let baseChangeName :=
    `VasiuICM.GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
  unless countConst baseChangeName comparisonVal >= 2 &&
      comparisonUsed.contains ``BialgEquiv.trans &&
      comparisonUsed.contains ``BialgEquiv.symm do
    throwError "focused represented-pi-closure regression: ambient comparison must compose \
      two represented coordinate base-change equivalences using `trans` and `symm`"

run_cmd liftTermElabM do
  let env <- getEnv
  let some genericVal :=
      (env.find? `VasiuICM.AE3RepresentedPiClosure.genericIdeal).bind
        (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused represented-pi-closure regression: generic ideal became opaque"
  let genericUsed := constsOf genericVal
  unless genericUsed.contains `VasiuICM.HopfIdeal.map &&
      genericUsed.contains `VasiuICM.PiLocalizedAE3Group.HPrime &&
      genericUsed.contains
        `VasiuICM.AE3RepresentedPiClosure.ambientGenericEquiv do
    throwError "focused represented-pi-closure regression: generic ideal is no longer the \
      transported ideal of the constructed `HPrime`"

  let some closureVal :=
      (env.find? `VasiuICM.AE3RepresentedPiClosure.closureInput).bind
        (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused represented-pi-closure regression: closure input became opaque"
  let closureUsed := constsOf closureVal
  unless closureUsed.contains
        `VasiuICM.PiGenericFibreSubgroupData.ofFlat &&
      closureUsed.contains `VasiuICM.AE3RepresentedPiClosure.integralAmbient &&
      closureUsed.contains `VasiuICM.AE3RepresentedPiClosure.genericIdeal do
    throwError "focused represented-pi-closure regression: closure input must be the \
      `PiGenericFibreSubgroupData.ofFlat` construction on the represented ambient"

run_cmd liftTermElabM do
  let env <- getEnv
  let some flatBoundaryInfo :=
      env.find? `VasiuICM.AE3RepresentedPiClosure.H0PrimeFlat
    | throwError "focused represented-pi-closure regression: H0Prime flatness missing"
  let some flatBoundaryVal := (flatBoundaryInfo.value? (allowOpaque := true))
    | throwError "focused represented-pi-closure regression: H0Prime flatness became opaque"
  let flatBoundaryUsed := constsOf flatBoundaryVal
  unless flatBoundaryUsed.contains ``Module.Flat &&
      flatBoundaryUsed.contains
        `VasiuICM.PiLocalizedAE3Group.FreeSourceData.H0Prime &&
      flatBoundaryUsed.contains
        `VasiuICM.AffineGroupHopf.ClosedSubgroup.toAffineGroup do
    throwError "focused represented-pi-closure regression: H0Prime flatness must be exactly \
      `Module.Flat` on its actual coordinate algebra"

  let some smoothVal :=
      (env.find? `VasiuICM.AE3RepresentedPiClosure.H0PrimeFlat_of_smooth).bind
        (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused represented-pi-closure regression: smooth-flat theorem became opaque"
  unless (constsOf smoothVal).contains ``Algebra.Smooth.flat do
    throwError "focused represented-pi-closure regression: smoothness must imply H0Prime \
      flatness through Mathlib's `Algebra.Smooth.flat`"

run_cmd liftTermElabM do
  let env <- getEnv
  let some finalInfo :=
      env.find? `VasiuICM.AE3RepresentedPiClosure.flatClosureDataOfH0PrimeFlat
    | throwError "focused represented-pi-closure regression: final constructor missing"
  let finalTypeUsed := constsOf finalInfo.type
  unless finalTypeUsed.contains ``Module.Flat &&
      finalTypeUsed.contains `VasiuICM.AE3RepresentedPiClosure.H0PrimeFlat &&
      finalTypeUsed.contains `VasiuICM.AE3RepresentedPiClosure.closureInput &&
      finalTypeUsed.contains `VasiuICM.PiGenericFibreSubgroupData.closureQuotient &&
      finalTypeUsed.contains `VasiuICM.PiFlatClosureGroupData do
    throwError "focused represented-pi-closure regression: the final constructor must \
      retain explicit flatness of the integral contracted quotient"
  let some finalVal := (finalInfo.value? (allowOpaque := true))
    | throwError "focused represented-pi-closure regression: final constructor became opaque"
  let finalUsed := constsOf finalVal
  unless finalUsed.contains
        `VasiuICM.PiGenericFibreSubgroupData.flatClosureGroupDataOfFlat &&
      finalUsed.contains
        `VasiuICM.AE3RepresentedPiClosure.genericFibreFlat_of_H0PrimeFlat do
    throwError "focused represented-pi-closure regression: final constructor must combine \
      explicit closure flatness with generic flatness derived from H0Prime"

end Moonenv.FocusedAE3RepresentedPiClosure
