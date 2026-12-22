import RequestProject.Audit.EnvironmentGates
import RequestProject.Conditional.AE3ConstructedPiFlatClosure

/-!
# Focused flatness gate for the constructed pi-localized closure

This environment-level regression guard records the exact mathematical
boundary of the flat-closure adapter.  Flatness of `H0Prime` is stated on its
actual coordinate algebra, generic flatness is derived by base change and
quotient transport, and flatness of the integral contracted quotient remains
an explicit input to the final constructor.
-/

open Lean Elab Command Meta Moonenv

namespace Moonenv.FocusedAE3ConstructedPiFlatClosure

run_cmd liftTermElabM do
  let env <- getEnv
  for needed in
      [`VasiuICM.AffineGroupHopf.ClosedSubgroup.baseChange_toAffineGroup_flat,
       `VasiuICM.AE3ConstructedPiClosureData.H0PrimeFlat,
       `VasiuICM.AE3ConstructedPiClosureData.genericQuotientEquiv,
       `VasiuICM.AE3ConstructedPiClosureData.genericFibreFlat_of_H0PrimeFlat,
       `VasiuICM.AE3ConstructedPiClosureData.flatClosureDataOfH0PrimeFlat] do
    unless env.contains needed do
      throwError "focused constructed-flat-closure regression: `{needed}` is missing"

run_cmd liftTermElabM do
  let env <- getEnv
  let some boundaryInfo :=
      env.find? `VasiuICM.AE3ConstructedPiClosureData.H0PrimeFlat
    | throwError "focused constructed-flat-closure regression: H0Prime boundary missing"
  let some boundaryVal := (boundaryInfo.value? (allowOpaque := true))
    | throwError "focused constructed-flat-closure regression: H0Prime boundary became opaque"
  let boundaryUsed := constsOf boundaryVal
  unless boundaryUsed.contains ``Module.Flat &&
      boundaryUsed.contains
        `VasiuICM.PiLocalizedAE3Group.FreeSourceData.H0Prime &&
      boundaryUsed.contains
        `VasiuICM.AffineGroupHopf.ClosedSubgroup.toAffineGroup do
    throwError "focused constructed-flat-closure regression: H0Prime flatness must be exactly \
      `Module.Flat` on the actual coordinate algebra of `FreeSourceData.H0Prime`"

run_cmd liftTermElabM do
  let env <- getEnv
  let some baseChangeVal :=
      (env.find?
        `VasiuICM.AffineGroupHopf.ClosedSubgroup.baseChange_toAffineGroup_flat).bind
          (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused constructed-flat-closure regression: base-change theorem became opaque"
  let baseChangeUsed := constsOf baseChangeVal
  unless baseChangeUsed.contains ``Module.Flat.baseChange &&
      baseChangeUsed.contains
        `VasiuICM.AffineGroupHopf.ClosedSubgroup.baseChangeQuotAlgEquiv &&
      baseChangeUsed.contains ``Module.Flat.of_linearEquiv do
    throwError "focused constructed-flat-closure regression: closed-subgroup base change no \
      longer proves flatness using scalar extension and quotient transport"

  let some quotientVal :=
      (env.find?
        `VasiuICM.AE3ConstructedPiClosureData.genericQuotientEquiv).bind
          (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused constructed-flat-closure regression: generic quotient transport \
        became opaque"
  let quotientUsed := constsOf quotientVal
  unless quotientUsed.contains ``Ideal.quotientEquivAlg &&
      quotientUsed.contains
        `VasiuICM.AE3ConstructedPiClosureData.ambientGenericEquiv do
    throwError "focused constructed-flat-closure regression: generic quotient is no longer \
      transported through the represented ambient comparison"

  let some genericVal :=
      (env.find?
        `VasiuICM.AE3ConstructedPiClosureData.genericFibreFlat_of_H0PrimeFlat).bind
          (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused constructed-flat-closure regression: generic-flatness derivation \
        became opaque"
  let genericUsed := constsOf genericVal
  unless genericUsed.contains
        `VasiuICM.AffineGroupHopf.ClosedSubgroup.baseChange_toAffineGroup_flat &&
      genericUsed.contains
        `VasiuICM.AE3ConstructedPiClosureData.genericQuotientEquiv &&
      genericUsed.contains ``Module.Flat.of_linearEquiv do
    throwError "focused constructed-flat-closure regression: generic flatness is no longer \
      derived from H0Prime by subgroup base change and quotient transport"

run_cmd liftTermElabM do
  let env <- getEnv
  let fields := getStructureFields env `VasiuICM.AE3ConstructedPiClosureData
  unless fields.size == 1 && fields.contains `ambientGenericEquiv do
    throwError "focused constructed-flat-closure regression: the closure adapter must keep \
      exactly its ambient comparison field; flatness must not become source data"

  let some finalInfo :=
      env.find? `VasiuICM.AE3ConstructedPiClosureData.flatClosureDataOfH0PrimeFlat
    | throwError "focused constructed-flat-closure regression: final constructor missing"
  let finalTypeUsed := constsOf finalInfo.type
  unless finalTypeUsed.contains ``Module.Flat &&
      finalTypeUsed.contains
        `VasiuICM.AE3ConstructedPiClosureData.H0PrimeFlat &&
      finalTypeUsed.contains
        `VasiuICM.AE3ConstructedPiClosureData.closureInput &&
      finalTypeUsed.contains `VasiuICM.PiGenericFibreSubgroupData.closureQuotient &&
      finalTypeUsed.contains `VasiuICM.PiFlatClosureGroupData do
    throwError "focused constructed-flat-closure regression: final construction must take \
      explicit flatness of the integral contracted quotient and return flat closure data"

  let some finalVal := (finalInfo.value? (allowOpaque := true))
    | throwError "focused constructed-flat-closure regression: final constructor became opaque"
  let finalUsed := constsOf finalVal
  unless finalUsed.contains
        `VasiuICM.AE3PiClosureSource.flatClosureDataOfFlat &&
      finalUsed.contains
        `VasiuICM.AE3ConstructedPiClosureData.genericFibreFlat_of_H0PrimeFlat do
    throwError "focused constructed-flat-closure regression: final constructor no longer \
      combines explicit closure flatness with the derived generic flatness proof"

end Moonenv.FocusedAE3ConstructedPiFlatClosure
