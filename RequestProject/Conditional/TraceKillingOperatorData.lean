import RequestProject.Verified.PerfectRestrictionOrthogonalDecomposition
import RequestProject.Conditional.DerivedOperatorTensorData

/-!
# Operator package from distinct trace and Killing inputs

This file formalizes the preferred source-facing input for the first paragraph
of Proposition `prop:lie-recovery` of `Vasiu_integral_models_streamlined.tex`.
Perfectness of the ambient trace pairing and its restriction derives the
orthogonal decomposition, while a logically distinct supplied Killing
pairing constructs `B` and `B*`.
-/

universe uR uE

/-- **Distinct trace-restriction and Killing inputs for Proposition
`prop:lie-recovery`.**  `traceRestriction.restrictedPairing` derives the
orthogonal projector; `killingEquiv` derives `B` and `B*`.  They are not
identified. -/
structure TraceKillingOperatorData (R : Type uR) (E : Type uE) [CommRing R]
    [AddCommGroup E] [Module R E] where
  traceRestriction : PerfectRestrictionData R E
  killingEquiv : traceRestriction.summand ≃ₗ[R]
    Module.Dual R traceRestriction.summand

namespace TraceKillingOperatorData

variable {R : Type uR} {E : Type uE} [CommRing R]
  [AddCommGroup E] [Module R E] (T : TraceKillingOperatorData R E)

/-- **Derived old-style operator package for Proposition
`prop:lie-recovery`.**  The direct summand is now obtained from perfect trace
restriction rather than supplied as primitive. -/
noncomputable def toDerivedOperatorTensorData : DerivedOperatorTensorData R E where
  directSummand := T.traceRestriction.toDirectSummandData
  killingEquiv := T.killingEquiv

/-- **Trace-derived projector `π₀` in Proposition `prop:lie-recovery`.** -/
noncomputable def projector : E →ₗ[R] E :=
  T.toDerivedOperatorTensorData.projector

/-- **Killing-pairing operator `B` in Proposition `prop:lie-recovery`.** -/
noncomputable def B : E →ₗ[R] Module.Dual R E :=
  T.toDerivedOperatorTensorData.B

/-- **Inverse Killing-pairing operator `B*` in Proposition
`prop:lie-recovery`.** -/
noncomputable def Bstar : Module.Dual R E →ₗ[R] E :=
  T.toDerivedOperatorTensorData.Bstar

/-- **The complement used by the operator package is exactly the oriented
trace-orthogonal complement in Proposition `prop:lie-recovery`.** -/
theorem trace_orthogonal_complement :
    T.toDerivedOperatorTensorData.directSummand.complement =
      T.traceRestriction.orthogonalComplement :=
  rfl

/-- **Identity `B* B = π₀` derived from distinct perfect trace and Killing
inputs in Proposition `prop:lie-recovery`.** -/
theorem Bstar_B_eq_projector :
    T.Bstar.comp T.B = T.projector := by
  exact T.toDerivedOperatorTensorData.Bstar_B_eq_projector

/-- **Literal identity `B B* = π₀.dualMap` derived from distinct perfect trace
and Killing inputs in Proposition `prop:lie-recovery`.** -/
theorem B_Bstar_eq_projector_dualMap :
    T.B.comp T.Bstar = T.toDerivedOperatorTensorData.directSummand.projector.dualMap := by
  exact T.toDerivedOperatorTensorData.pairingData.B_comp_Bstar_eq_projector_dualMap

end TraceKillingOperatorData

/-- **First algebraic paragraph of Proposition `prop:lie-recovery`, derived
from perfect ambient trace restriction and a distinct perfect Killing
pairing.**  The conclusion gives the trace-orthogonal direct sum, exact image
and kernel of `π₀`, and the two operator identities.  It makes no reductivity,
smoothness, root-group, or mixed-tensor degree claim. -/
theorem trace_and_killing_perfect_give_first_lie_recovery_paragraph
    {R : Type uR} {E : Type uE} [CommRing R] [AddCommGroup E] [Module R E]
    (T : TraceKillingOperatorData R E) :
    IsCompl T.traceRestriction.summand T.traceRestriction.orthogonalComplement ∧
      LinearMap.range T.projector = T.traceRestriction.summand ∧
      LinearMap.ker T.projector = T.traceRestriction.orthogonalComplement ∧
      T.Bstar.comp T.B = T.projector ∧
      T.B.comp T.Bstar =
        T.toDerivedOperatorTensorData.directSummand.projector.dualMap := by
  refine ⟨T.traceRestriction.isCompl_orthogonalComplement, ?_, ?_,
    T.Bstar_B_eq_projector, T.B_Bstar_eq_projector_dualMap⟩
  · exact T.toDerivedOperatorTensorData.projector_image_is_direct_summand
  · exact T.toDerivedOperatorTensorData.directSummand.ker_projector
