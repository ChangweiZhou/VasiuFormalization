import RequestProject.Audit.EnvironmentGates
import RequestProject.Conditional.AE3ContractedQuotientFlatness
import RequestProject.Concrete.ZariskiFlatCoverSharpness

/-!
# Focused gate for the flat-cover route to chart flatness

This gate pins the advance recorded in
`RequestProject/Verified/FlatCoverDescent.lean` and its use in
`RequestProject/Conditional/AE3ContractedQuotientFlatness.lean`: flatness of the
actual contracted quotient may be checked on a finite family of flat algebras
that only *jointly* cover the spectrum of its base.

It checks that

* the general descent theorems and the Zariski instance exist;
* the flat-cover criterion for the contracted quotient really goes through the
  general descent theorem, and not through the smoothness, freeness or
  torsion-freeness criteria;
* the sharpness witnesses over `ℤ` exist, so the criterion is a genuine gain
  over one-algebra faithfully flat descent;
* nothing here depends on a nonstandard axiom.
-/

open Lean Elab Command Meta Moonenv

namespace Moonenv.FocusedFlatCoverDescent

private def flatness : Name := `VasiuICM.PiContractedQuotientFlatness

private def globalClosure : Name := `VasiuICM.AE3RepresentedPiClosure

private def componentClosure : Name := `VasiuICM.AE3RepresentedComponentPiClosure

run_cmd liftTermElabM do
  let env ← getEnv
  for needed in
      [`VasiuICM.Module.Flat.of_flat_tensorProduct_of_faithfullyFlat,
       `VasiuICM.Module.Flat.pi_of_fintype,
       `VasiuICM.Module.FaithfullyFlat.pi_of_maximal_cover,
       `VasiuICM.Module.Flat.of_flat_cover,
       `VasiuICM.Module.flat_iff_flat_cover,
       `VasiuICM.Module.map_smul_top_tensor,
       `VasiuICM.Module.FaithfullyFlat.of_faithfullyFlat_cover,
       `VasiuICM.Module.faithfullyFlat_iff_faithfullyFlat_cover,
       `VasiuICM.Module.map_localizationAway_ne_top,
       `VasiuICM.Module.FaithfullyFlat.pi_localizationAway_of_span_eq_top,
       `VasiuICM.Module.Flat.of_flat_localizationAway_cover,
       `VasiuICM.Module.Flat.of_flat_two_localizationAway,
       `VasiuICM.Module.not_faithfullyFlat_localizationAway,
       `VasiuICM.ZariskiFlatCoverSharpness.span_two_three_eq_top,
       `VasiuICM.ZariskiFlatCoverSharpness.not_faithfullyFlat_two,
       `VasiuICM.ZariskiFlatCoverSharpness.not_faithfullyFlat_three,
       `VasiuICM.ZariskiFlatCoverSharpness.faithfullyFlat_pi_two_three,
       flatness ++ `flat_of_flatCover,
       flatness ++ `flat_of_localizationAway_cover,
       globalClosure ++ `flatClosureDataOfH0PrimeFlatOfFlatCover,
       globalClosure ++ `flatClosureDataOfH0PrimeFlatOfLocalizationAwayCover,
       globalClosure ++ `hasHopfClosureOfH0PrimeFlatOfFlatCover,
       componentClosure ++ `flatClosureDataOfH0PrimeFlatOfFlatCover,
       componentClosure ++ `hasHopfClosureOfH0PrimeFlatOfFlatCover,
       componentClosure ++ `toComponentClosureDataOfFlatCover] do
    unless env.contains needed do
      throwError "focused flat-cover regression: `{needed}` is missing"

/-! The contracted-quotient criterion must be the general flat-cover descent
theorem, and not one of the geometric or torsion-freeness criteria. -/
run_cmd liftTermElabM do
  let env ← getEnv
  let some val := (env.find? (flatness ++ `flat_of_flatCover)).bind (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused flat-cover regression: criterion opaque"
  let used := constsOf val
  unless used.contains `VasiuICM.Module.Flat.of_flat_cover do
    throwError "focused flat-cover regression: the contracted-quotient criterion no \
      longer goes through the general flat-cover descent theorem"
  if used.contains (flatness ++ `flat_of_smooth) ||
      used.contains (flatness ++ `flat_of_maximalLocalizationFree) ||
      used.contains (flatness ++ `flat_of_torsion_eq_bot) then
    throwError "focused flat-cover regression: the flat-cover criterion silently \
      reuses one of the earlier flatness criteria"

/-! The descent theorem itself must use faithful flatness of the product of the
cover, i.e. the joint cover condition, and not a member-wise assumption. -/
run_cmd liftTermElabM do
  let env ← getEnv
  let some val := (env.find? `VasiuICM.Module.Flat.of_flat_cover).bind (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused flat-cover regression: descent theorem opaque"
  let used := constsOf val
  unless used.contains `VasiuICM.Module.FaithfullyFlat.pi_of_maximal_cover do
    throwError "focused flat-cover regression: the descent no longer derives \
      faithful flatness of the product from the cover condition"

end Moonenv.FocusedFlatCoverDescent

#print axioms VasiuICM.Module.Flat.of_flat_tensorProduct_of_faithfullyFlat
#print axioms VasiuICM.Module.FaithfullyFlat.pi_of_maximal_cover
#print axioms VasiuICM.Module.Flat.of_flat_cover
#print axioms VasiuICM.Module.flat_iff_flat_cover
#print axioms VasiuICM.Module.FaithfullyFlat.of_faithfullyFlat_cover
#print axioms VasiuICM.Module.faithfullyFlat_iff_faithfullyFlat_cover
#print axioms VasiuICM.Module.FaithfullyFlat.pi_localizationAway_of_span_eq_top
#print axioms VasiuICM.Module.Flat.of_flat_localizationAway_cover
#print axioms VasiuICM.Module.Flat.of_flat_two_localizationAway
#print axioms VasiuICM.Module.not_faithfullyFlat_localizationAway
#print axioms VasiuICM.ZariskiFlatCoverSharpness.not_faithfullyFlat_two
#print axioms VasiuICM.ZariskiFlatCoverSharpness.not_faithfullyFlat_three
#print axioms VasiuICM.ZariskiFlatCoverSharpness.faithfullyFlat_pi_two_three
#print axioms VasiuICM.PiContractedQuotientFlatness.flat_of_flatCover
#print axioms VasiuICM.PiContractedQuotientFlatness.flat_of_localizationAway_cover
#print axioms
  VasiuICM.AE3RepresentedComponentPiClosure.toComponentClosureDataOfFlatCover
