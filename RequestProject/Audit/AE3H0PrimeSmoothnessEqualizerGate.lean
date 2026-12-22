import RequestProject.Audit.EnvironmentGates
import RequestProject.Conditional.AE3H0PrimeRootBigCellSmoothness
import RequestProject.Conditional.AE3RepresentedEqualizerEffectivity

/-!
# Focused gate for root-big-cell smoothness and represented equalizer effectivity

This standalone gate pins the concrete factorization and principal-open route
to smoothness of `H₀'`, and the canonical represented equalizer construction
used by global amalgamation.  It does not run the full semantic-gate harness.
-/

open Lean Elab Command Meta Moonenv

namespace Moonenv.FocusedAE3H0PrimeSmoothnessEqualizer

private partial def hasDirectBinderType (target : Name) : Expr → Bool
  | .forallE _ domain body _ =>
      (match domain.getAppFn with
       | .const n _ => n == target
       | _ => false) || hasDirectBinderType target body
  | .mdata _ body => hasDirectBinderType target body
  | _ => false

run_cmd liftTermElabM do
  let env <- getEnv
  for needed in
      [`VasiuICM.H0PrimeRootBigCell.PrincipalSmoothCover,
       `VasiuICM.H0PrimeRootBigCell.PrincipalSmoothCover.smooth,
       `VasiuICM.H0PrimeRootBigCell.factoredBigCellMap,
       `VasiuICM.H0PrimeRootBigCell.RootBigCellPrincipalCover,
       `VasiuICM.H0PrimeRootBigCell.RootBigCellPrincipalCover.smooth_away,
       `VasiuICM.H0PrimeRootBigCell.RootBigCellPrincipalCover.smooth,
       `VasiuICM.H0PrimeRootBigCell.Certificate,
       `VasiuICM.H0PrimeRootBigCell.Certificate.rootMapIntoH0Prime,
       `VasiuICM.H0PrimeRootBigCell.Certificate.torusMapIntoH0Prime,
       `VasiuICM.H0PrimeRootBigCell.Certificate.H0Prime_ideal_le_rootSubgroup,
       `VasiuICM.H0PrimeRootBigCell.Certificate.torusFactor_annihilates_H0PrimeIdeal,
       `VasiuICM.H0PrimeRootBigCell.Certificate.principalSmoothCover,
       `VasiuICM.H0PrimeRootBigCell.Certificate.H0PrimeSmooth,
       `VasiuICM.H0PrimeRootBigCell.Certificate.H0PrimeFlat,
       `VasiuICM.H0PrimeRootBigCell.representedGlobalHasHopfClosure,
       `VasiuICM.H0PrimeRootBigCell.representedComponentHasHopfClosure,
       `VasiuICM.AE3RepresentedAmalgamPilot.localDescentData,
       `VasiuICM.AE3RepresentedAmalgamPilot.diagramEqualizerEquiv,
       `VasiuICM.AE3RepresentedAmalgamPilot.descendedCoordinateEquiv,
       `VasiuICM.AE3RepresentedAmalgamPilot.descendedEvaluationAlgHom,
       `VasiuICM.AE3RepresentedAmalgamPilot.EqualizerEvaluationCompatibility,
       `VasiuICM.AE3RepresentedAmalgamPilot.equalizerEvaluationBialgHom,
       `VasiuICM.AE3RepresentedAmalgamPilot.toAffineGroupDescentEffectivity,
       `VasiuICM.CorrectedAE3Global.GlobalAmalgamationData.ofRepresentedEqualizer] do
    unless env.contains needed do
      throwError "focused H0Prime/equalizer regression: `{needed}` is missing"

/-! The source certificate must carry concrete root, torus, and big-cell
factorizations through the actual `H₀'` ideal. -/
run_cmd liftTermElabM do
  let env <- getEnv
  let fields := getStructureFields env `VasiuICM.H0PrimeRootBigCell.Certificate
  for field in
      [`rootData, `bigCell, `subgroup_eq, `root_factors, `torus_factors,
       `torus_smooth, `Cover, `coverElement,
       `cover_span_eq_top, `localizedBigCell_bijective] do
    unless fields.contains field do
      throwError "focused H0Prime/equalizer regression: Certificate lost concrete field \
        `{field}`"

  -- The big-cell factorization is *derived* from `root_factors` and
  -- `torus_factors` rather than carried as a further certificate field; the
  -- derivation itself must therefore stay in the environment.
  unless env.contains `VasiuICM.H0PrimeRootBigCell.rootTorusRootMap_annihilates do
    throwError "focused H0Prime/equalizer regression: the derivation of the big-cell \
      factorization from the root and torus factorizations is missing"

  let some rootVal :=
      (env.find?
        `VasiuICM.H0PrimeRootBigCell.Certificate.rootMapIntoH0Prime).bind
          (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused H0Prime/equalizer regression: root factor map became opaque"
  let rootUsed := constsOf rootVal
  unless rootUsed.contains ``Ideal.Quotient.liftₐ &&
      rootUsed.contains
        `VasiuICM.H0PrimeRootBigCell.Certificate.root_factors do
    throwError "focused H0Prime/equalizer regression: root maps must factor through the \
      actual H0Prime quotient using `root_factors`"

  let some torusVal :=
      (env.find?
        `VasiuICM.H0PrimeRootBigCell.Certificate.torusMapIntoH0Prime).bind
          (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused H0Prime/equalizer regression: torus factor map became opaque"
  let torusUsed := constsOf torusVal
  unless torusUsed.contains ``Ideal.Quotient.liftₐ &&
      torusUsed.contains
        `VasiuICM.H0PrimeRootBigCell.Certificate.torus_factors do
    throwError "focused H0Prime/equalizer regression: torus maps must factor through the \
      actual H0Prime quotient using `torus_factors`"

  let some bigCellVal :=
      (env.find? `VasiuICM.H0PrimeRootBigCell.factoredBigCellMap).bind
        (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused H0Prime/equalizer regression: big-cell factor map became opaque"
  unless (constsOf bigCellVal).contains ``Ideal.Quotient.liftₐ do
    throwError "focused H0Prime/equalizer regression: the big-cell map must factor through \
      the actual closed-subgroup quotient"

/-! The root-built charts must be genuine principal localizations covering
the actual quotient. -/
run_cmd liftTermElabM do
  let env <- getEnv
  let rootFields :=
    getStructureFields env `VasiuICM.H0PrimeRootBigCell.RootBigCellPrincipalCover
  for field in
      [`coordinateMap, `torus_smooth, `Cover, `coverElement,
       `cover_span_eq_top, `localizedBigCell_bijective] do
    unless rootFields.contains field do
      throwError "focused H0Prime/equalizer regression: root principal cover lost \
        `{field}`"

  let some awayVal :=
      (env.find?
        `VasiuICM.H0PrimeRootBigCell.RootBigCellPrincipalCover.smooth_away).bind
          (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused H0Prime/equalizer regression: chart smoothness became opaque"
  let awayUsed := constsOf awayVal
  unless awayUsed.contains ``Localization.awayMapₐ &&
      awayUsed.contains ``AlgEquiv.ofBijective &&
      awayUsed.contains ``Algebra.Smooth.of_isLocalization_Away &&
      awayUsed.contains
        `VasiuICM.H0PrimeRootBigCell.representedBigCellDomain_isSmooth do
    throwError "focused H0Prime/equalizer regression: chart smoothness must use the actual \
      localization map, its bijectivity, and smooth root/torus domain"

  let coverFields :=
    getStructureFields env `VasiuICM.H0PrimeRootBigCell.PrincipalSmoothCover
  for field in [`element, `span_range_eq_top, `smooth_away] do
    unless coverFields.contains field do
      throwError "focused H0Prime/equalizer regression: principal smooth cover lost \
        `{field}`"
  let some coverSmoothVal :=
      (env.find?
        `VasiuICM.H0PrimeRootBigCell.PrincipalSmoothCover.smooth).bind
          (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused H0Prime/equalizer regression: smooth-locus proof became opaque"
  let coverUsed := constsOf coverSmoothVal
  unless coverUsed.contains ``Algebra.smoothLocus_eq_univ_iff &&
      coverUsed.contains ``Algebra.basicOpen_subset_smoothLocus_iff_smooth &&
      coverUsed.contains
        `VasiuICM.H0PrimeRootBigCell.PrincipalSmoothCover.span_range_eq_top do
    throwError "focused H0Prime/equalizer regression: global smoothness must be proved from \
      the spanning principal cover through Mathlib's smooth locus"

/-! The locality theorem must prove actual H0Prime smoothness, then the exact
flatness proposition used by represented closure. -/
run_cmd liftTermElabM do
  let env <- getEnv
  let some smoothInfo :=
      env.find? `VasiuICM.H0PrimeRootBigCell.Certificate.H0PrimeSmooth
    | throwError "focused H0Prime/equalizer regression: H0Prime smoothness missing"
  let smoothTypeUsed := constsOf smoothInfo.type
  unless smoothTypeUsed.contains
      `VasiuICM.AE3RepresentedPiClosure.H0PrimeSmooth do
    throwError "focused H0Prime/equalizer regression: root cover no longer proves the actual \
      H0Prime smoothness proposition"
  let some smoothVal := (smoothInfo.value? (allowOpaque := true))
    | throwError "focused H0Prime/equalizer regression: H0Prime smoothness became opaque"
  unless (constsOf smoothVal).contains
      `VasiuICM.H0PrimeRootBigCell.PrincipalSmoothCover.smooth do
    throwError "focused H0Prime/equalizer regression: H0Prime smoothness no longer comes \
      from the principal cover locality theorem"

  let some flatInfo :=
      env.find? `VasiuICM.H0PrimeRootBigCell.Certificate.H0PrimeFlat
    | throwError "focused H0Prime/equalizer regression: H0Prime flatness missing"
  unless (constsOf flatInfo.type).contains
      `VasiuICM.AE3RepresentedPiClosure.H0PrimeFlat do
    throwError "focused H0Prime/equalizer regression: certificate no longer returns the \
      exact represented H0PrimeFlat proposition"
  let some flatVal := (flatInfo.value? (allowOpaque := true))
    | throwError "focused H0Prime/equalizer regression: H0Prime flatness became opaque"
  unless (constsOf flatVal).contains
      `VasiuICM.AE3RepresentedPiClosure.H0PrimeFlat_of_groupSmooth do
    throwError "focused H0Prime/equalizer regression: H0PrimeFlat must be derived from the \
      proved group smoothness"

/-! The source and contracted covers must close the actual global and chart
Hopf contractions. -/
run_cmd liftTermElabM do
  let env <- getEnv
  let some globalVal :=
      (env.find?
        `VasiuICM.H0PrimeRootBigCell.representedGlobalHasHopfClosure).bind
          (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused H0Prime/equalizer regression: global Hopf closure became opaque"
  let globalUsed := constsOf globalVal
  unless globalUsed.contains
        `VasiuICM.H0PrimeRootBigCell.Certificate.H0PrimeFlat &&
      globalUsed.contains
        `VasiuICM.H0PrimeRootBigCell.RootBigCellPrincipalCover.smooth &&
      globalUsed.contains
        `VasiuICM.AE3RepresentedPiClosure.hasHopfClosureOfH0PrimeFlatOfSmooth do
    throwError "focused H0Prime/equalizer regression: global Hopf closure must combine the \
      source H0Prime certificate with smoothness of the actual contraction"

  let some componentVal :=
      (env.find?
        `VasiuICM.H0PrimeRootBigCell.representedComponentHasHopfClosure).bind
          (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused H0Prime/equalizer regression: component Hopf closure became opaque"
  let componentUsed := constsOf componentVal
  unless componentUsed.contains
        `VasiuICM.H0PrimeRootBigCell.Certificate.H0PrimeFlat &&
      componentUsed.contains
        `VasiuICM.H0PrimeRootBigCell.RootBigCellPrincipalCover.smooth &&
      componentUsed.contains
        `VasiuICM.AE3RepresentedComponentPiClosure.hasHopfClosureOfH0PrimeFlatOfSmooth do
    throwError "focused H0Prime/equalizer regression: chart Hopf closure must combine the \
      source certificate with smoothness of the actual chart contraction"

/-! The represented equalizer path must construct its local data, coordinate
comparison, evaluation maps, and effectivity package canonically. -/
run_cmd liftTermElabM do
  let env <- getEnv
  let some localVal :=
      (env.find? `VasiuICM.AE3RepresentedAmalgamPilot.localDescentData).bind
        (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused H0Prime/equalizer regression: local descent data became opaque"
  unless (constsOf localVal).contains ``AlgEquiv.refl do
    throwError "focused H0Prime/equalizer regression: represented local coordinate \
      comparison must remain the identity equivalence"

  let some evalVal :=
      (env.find?
        `VasiuICM.AE3RepresentedAmalgamPilot.equalizerEvaluationBialgHom).bind
          (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused H0Prime/equalizer regression: equalizer evaluation became opaque"
  let evalUsed := constsOf evalVal
  unless evalUsed.contains
        `VasiuICM.AE3RepresentedAmalgamPilot.descendedEvaluationAlgHom &&
      evalUsed.contains
        `VasiuICM.AE3RepresentedAmalgamPilot.EqualizerEvaluationCompatibility.counit &&
      evalUsed.contains
        `VasiuICM.AE3RepresentedAmalgamPilot.EqualizerEvaluationCompatibility.comul do
    throwError "focused H0Prime/equalizer regression: local pullbacks must be canonical \
      evaluations bundled using exact counit/comultiplication compatibility"

  let some effectivityVal :=
      (env.find?
        `VasiuICM.AE3RepresentedAmalgamPilot.toAffineGroupDescentEffectivity).bind
          (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused H0Prime/equalizer regression: represented effectivity became opaque"
  let effectivityUsed := constsOf effectivityVal
  unless effectivityUsed.contains
        `VasiuICM.AE3RepresentedAmalgamPilot.descendedAffineGroup &&
      effectivityUsed.contains
        `VasiuICM.AE3RepresentedAmalgamPilot.descendedCoordinateEquiv &&
      effectivityUsed.contains
        `VasiuICM.AE3RepresentedAmalgamPilot.equalizerEvaluationBialgHom do
    throwError "focused H0Prime/equalizer regression: effectivity must construct the \
      descended group, coordinate equivalence, and local pullbacks from the equalizer"

/-! The global adapter may use the canonical constructions but may not ask
the caller for local-data or effectivity objects. -/
run_cmd liftTermElabM do
  let env <- getEnv
  let some adapterInfo :=
      env.find?
        `VasiuICM.CorrectedAE3Global.GlobalAmalgamationData.ofRepresentedEqualizer
    | throwError "focused H0Prime/equalizer regression: global equalizer adapter missing"
  let adapterType := adapterInfo.type
  if hasDirectBinderType
      `VasiuICM.FiniteAffineAmalgamDiagram.LocalAffineGroupDescentData adapterType then
    throwError "focused H0Prime/equalizer regression: ofRepresentedEqualizer regained a \
      caller-supplied localData argument"
  if hasDirectBinderType
      `VasiuICM.FiniteAffineAmalgamDiagram.AffineGroupDescentEffectivity adapterType then
    throwError "focused H0Prime/equalizer regression: ofRepresentedEqualizer regained a \
      caller-supplied effectivity argument"
  let some adapterVal := (adapterInfo.value? (allowOpaque := true))
    | throwError "focused H0Prime/equalizer regression: global equalizer adapter became opaque"
  let adapterUsed := constsOf adapterVal
  unless adapterUsed.contains
        `VasiuICM.AE3RepresentedAmalgamPilot.localDescentData &&
      adapterUsed.contains
        `VasiuICM.AE3RepresentedAmalgamPilot.toAffineGroupDescentEffectivity do
    throwError "focused H0Prime/equalizer regression: global adapter must fill localData and \
      effectivity from the represented pilot's canonical constructions"

end Moonenv.FocusedAE3H0PrimeSmoothnessEqualizer
