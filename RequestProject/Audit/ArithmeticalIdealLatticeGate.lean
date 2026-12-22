import RequestProject.Audit.EnvironmentGates
import RequestProject.Concrete.PolynomialChartPatchingObstruction

/-!
# Focused gate for the arithmeticity characterization of the patching law

This gate pins the advance recorded in
`RequestProject/Verified/ArithmeticalIdealLattice.lean` and its concrete
counterpart `RequestProject/Concrete/PolynomialChartPatchingObstruction.lean`:
the distributivity law of `n`-fold Milnor patching holds for every chart family
over `R` **exactly** when `R` is arithmetical, and it genuinely fails over the
Noetherian domain `ℤ[X]`.

It checks that

* the local comparability theorem, the localization step, the characterization
  and its chart consequence all exist;
* the characterization really combines the new implication with the already
  available sufficient criterion, i.e. it is not a restatement of one direction;
* the `ℤ[X]` witness really refutes the lattice law and really derives
  non-arithmeticity from the characterization rather than assuming it;
* nothing here depends on a nonstandard axiom.
-/

open Lean Elab Command Meta Moonenv

namespace Moonenv.FocusedArithmeticalIdealLattice

private def obstruction : Name := `VasiuICM.PolynomialChartPatchingObstruction

run_cmd liftTermElabM do
  let env ← getEnv
  for needed in
      [`VasiuICM.inf_sup_le_of_sup_inf_le,
       `VasiuICM.Ideal.span_le_total_of_sup_inf_le,
       `VasiuICM.Ideal.le_total_of_sup_inf_le,
       `VasiuICM.Ideal.preValuationRing_of_sup_inf_le,
       `VasiuICM.Ideal.sup_inf_le_localization,
       `VasiuICM.Ideal.preValuationRing_localization_of_sup_inf_le,
       `VasiuICM.Ideal.sup_inf_le_iff_preValuationRing_localization,
       `VasiuICM.FamilyIdealQuotientEqualizer.distributive_forall_iff_preValuationRing_localization,
       `VasiuICM.FamilyIdealQuotientEqualizer.exists_not_distributive_of_not_preValuationRing,
       `VasiuICM.Ideal.sup_inf_le_of_surjective,
       `VasiuICM.Ideal.sup_inf_le_quotient,
       `VasiuICM.Ideal.preValuationRing_localization_quotient,
       `VasiuICM.FamilyIdealQuotientEqualizer.distributive_of_quotient_base,
       obstruction ++ `zxInfDvd,
       obstruction ++ `zxTwoMemSup,
       obstruction ++ `zxTwoNotMemInfSup,
       obstruction ++ `zxNotSupInfLe,
       obstruction ++ `zxChartNotDistributive,
       obstruction ++ `zxNotPreValuationRingLocalization] do
    unless env.contains needed do
      throwError "focused arithmeticity regression: `{needed}` is missing"

/-! The characterization must use both directions: the new implication through
the localization step, and the already available arithmetical criterion. -/
run_cmd liftTermElabM do
  let env ← getEnv
  let some val :=
      (env.find? `VasiuICM.Ideal.sup_inf_le_iff_preValuationRing_localization).bind
        (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused arithmeticity regression: characterization opaque"
  let used := constsOf val
  unless used.contains `VasiuICM.Ideal.preValuationRing_localization_of_sup_inf_le do
    throwError "focused arithmeticity regression: the characterization no longer proves \
      the new direction (distributive ⇒ arithmetical)"
  unless used.contains `VasiuICM.Ideal.sup_inf_le_of_preValuationRing_localization do
    throwError "focused arithmeticity regression: the characterization no longer uses \
      the arithmetical criterion for the converse direction"

/-! The new direction must go through the local comparability theorem. -/
run_cmd liftTermElabM do
  let env ← getEnv
  let some val :=
      (env.find? `VasiuICM.Ideal.preValuationRing_of_sup_inf_le).bind (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused arithmeticity regression: local step opaque"
  unless (constsOf val).contains `VasiuICM.Ideal.le_total_of_sup_inf_le do
    throwError "focused arithmeticity regression: the local step no longer derives \
      totality of the ideal lattice"
  let some val₂ :=
      (env.find? `VasiuICM.Ideal.le_total_of_sup_inf_le).bind (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused arithmeticity regression: totality step opaque"
  unless (constsOf val₂).contains `VasiuICM.Ideal.span_le_total_of_sup_inf_le do
    throwError "focused arithmeticity regression: totality is no longer reduced to \
      comparability of principal ideals"

/-! The `ℤ[X]` witness must derive non-arithmeticity from the characterization,
not assume it, and its chart failure must rest on the explicit evaluation
argument. -/
run_cmd liftTermElabM do
  let env ← getEnv
  let some val :=
      (env.find? (obstruction ++ `zxNotPreValuationRingLocalization)).bind (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused arithmeticity regression: witness opaque"
  let used := constsOf val
  unless used.contains `VasiuICM.Ideal.sup_inf_le_iff_preValuationRing_localization do
    throwError "focused arithmeticity regression: the ℤ[X] witness no longer goes \
      through the characterization"
  unless used.contains (obstruction ++ `zxNotSupInfLe) do
    throwError "focused arithmeticity regression: the ℤ[X] witness no longer uses the \
      refutation of the lattice law"
  let some val₂ :=
      (env.find? (obstruction ++ `zxTwoNotMemInfSup)).bind (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused arithmeticity regression: evaluation argument opaque"
  unless (constsOf val₂).contains (obstruction ++ `zxInfDvd) do
    throwError "focused arithmeticity regression: the ℤ[X] refutation no longer uses \
      divisibility of the intersection at X = -2"

end Moonenv.FocusedArithmeticalIdealLattice

#print axioms VasiuICM.inf_sup_le_of_sup_inf_le
#print axioms VasiuICM.Ideal.span_le_total_of_sup_inf_le
#print axioms VasiuICM.Ideal.le_total_of_sup_inf_le
#print axioms VasiuICM.Ideal.preValuationRing_of_sup_inf_le
#print axioms VasiuICM.Ideal.sup_inf_le_localization
#print axioms VasiuICM.Ideal.sup_inf_le_iff_preValuationRing_localization
#print axioms
  VasiuICM.FamilyIdealQuotientEqualizer.distributive_forall_iff_preValuationRing_localization
#print axioms
  VasiuICM.FamilyIdealQuotientEqualizer.exists_not_distributive_of_not_preValuationRing
#print axioms VasiuICM.Ideal.sup_inf_le_of_surjective
#print axioms VasiuICM.Ideal.sup_inf_le_quotient
#print axioms VasiuICM.Ideal.preValuationRing_localization_quotient
#print axioms VasiuICM.FamilyIdealQuotientEqualizer.distributive_of_quotient_base
#print axioms VasiuICM.PolynomialChartPatchingObstruction.zxNotSupInfLe
#print axioms VasiuICM.PolynomialChartPatchingObstruction.zxChartNotDistributive
#print axioms VasiuICM.PolynomialChartPatchingObstruction.zxNotPreValuationRingLocalization
