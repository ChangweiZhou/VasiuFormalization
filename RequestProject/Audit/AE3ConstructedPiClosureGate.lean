import RequestProject.Audit.EnvironmentGates
import RequestProject.Conditional.AE3ConstructedPiClosure

/-!
# Focused regression gate for represented GL base change and π-closure

This module checks only the declarations introduced by the 2026-08-15 P2
slice.  It deliberately does not run the repository-wide semantic catalogue.
-/

open Lean Elab Command Meta Moonenv

namespace Moonenv.FocusedAE3PiClosure

run_cmd liftTermElabM do
  let env ← getEnv
  for needed in
      [`VasiuICM.GeneralLinearCoordinate.coordinateBaseChangeEquiv_counit,
       `VasiuICM.GeneralLinearCoordinate.coordinateBaseChangeEquiv_comul,
       `VasiuICM.GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv,
       `VasiuICM.GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv_tmul] do
    unless env.contains needed do
      throwError "focused represented-GL regression: `{needed}` is missing"
  match env.find? `VasiuICM.GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv with
  | none => throwError "focused represented-GL regression: comparison missing"
  | some info =>
    unless info.type.getUsedConstants.contains ``BialgEquiv do
      throwError "focused represented-GL regression: comparison is not a `BialgEquiv`"
    let some val := (info.value? (allowOpaque := true)) | throwError
      "focused represented-GL regression: comparison became opaque"
    let used := constsOf val
    unless used.contains `BialgEquiv.ofAlgEquiv &&
        used.contains `VasiuICM.GeneralLinearCoordinate.coordinateBaseChangeEquiv do
      throwError "focused represented-GL regression: comparison is no longer built \
        from the proved coordinate scalar-extension equivalence"

run_cmd liftTermElabM do
  let env ← getEnv
  let fields := getStructureFields env `VasiuICM.AE3ConstructedPiClosureData
  unless fields.size == 1 && fields.contains `ambientGenericEquiv do
    throwError "focused π-closure regression: adapter must have exactly the sole \
      field `ambientGenericEquiv`"
  match env.find? `VasiuICM.AE3ConstructedPiClosureData.ambientGenericEquiv with
  | none => throwError "focused π-closure regression: ambient comparison missing"
  | some info =>
    let used := constsOf info.type
    unless used.contains ``BialgEquiv &&
        used.contains `VasiuICM.PiLocalizedAE3Group.AmbientPrime &&
        used.contains `VasiuICM.AffineGroupHopf.baseChange do
      throwError "focused π-closure regression: ambient comparison has the wrong type"
  for needed in
      [`VasiuICM.AE3ConstructedPiClosureData.genericIdeal,
       `VasiuICM.AE3ConstructedPiClosureData.genericSubgroup,
       `VasiuICM.AE3ConstructedPiClosureData.toAE3PiClosureSource,
       `VasiuICM.AE3ConstructedPiClosureData.closureInput,
       `VasiuICM.AE3ConstructedPiClosureData.closureInput_genericFibre,
       `VasiuICM.AE3ConstructedPiClosureData.schematicClosureIdeal,
       `VasiuICM.AE3ConstructedPiClosureData.HasHopfClosure,
       `VasiuICM.AE3ConstructedPiClosureData.closedSubgroup,
       `VasiuICM.AE3ConstructedPiClosureData.closedSubgroup_ideal] do
    unless env.contains needed do
      throwError "focused π-closure regression: `{needed}` is missing"
  let some genericVal :=
      (env.find? `VasiuICM.AE3ConstructedPiClosureData.genericIdeal).bind
        (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused π-closure regression: `genericIdeal` became opaque"
  let genericUsed := constsOf genericVal
  unless genericUsed.contains `VasiuICM.HopfIdeal.map &&
      genericUsed.contains `VasiuICM.PiLocalizedAE3Group.HPrime do
    throwError "focused π-closure regression: `genericIdeal` is no longer transported \
      from the constructed `HPrime`"
  let some closureVal :=
      (env.find? `VasiuICM.AE3ConstructedPiClosureData.schematicClosureIdeal).bind
        (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused π-closure regression: contraction became opaque"
  unless (constsOf closureVal).contains
      `VasiuICM.AE3ConstructedPiClosureData.closureInput do
    throwError "focused π-closure regression: schematic closure is no longer the \
      contraction of the constructed input"

end Moonenv.FocusedAE3PiClosure
