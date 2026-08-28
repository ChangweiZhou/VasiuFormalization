import RequestProject.Verified.BasedEndomorphismTracePairing
import RequestProject.Conditional.TraceKillingOperatorData

/-!
# Source-facing trace restriction and Killing operator data

This file specializes the first paragraph of Proposition `prop:lie-recovery`
of `Vasiu_integral_models_streamlined.tex` to `E = End_R(M)`.  The ambient
pairing is the canonical perfect trace pairing; only its perfect restriction
to the supplied Lie submodule and the distinct Killing equivalence remain
source-specific inputs.
-/

universe uR uM

noncomputable section

variable (R : Type uR) (M : Type uM) [CommRing R] [AddCommGroup M]
  [Module R M] [Module.Free R M] [Module.Finite R M]

/-- **Source-specific trace-restriction input in Proposition
`prop:lie-recovery`.**  The ambient pairing is not a field: it is fixed to the
canonical pairing `Tr(XY)`.  Only perfection of its restriction to `g` and
literal compatibility are supplied. -/
structure EndTraceRestrictionData where
  g : Submodule R (Module.End R M)
  restrictedTraceEquiv : g ≃ₗ[R] Module.Dual R g
  restriction_compatibility : ∀ x : g,
    g.subtype.dualMap (endomorphismTracePairingEquiv (R := R) (M := M) x) =
      restrictedTraceEquiv x

namespace EndTraceRestrictionData

variable {R M} (D : EndTraceRestrictionData R M)

/-- **Perfect-restriction package for Proposition `prop:lie-recovery`, now
using the actual endomorphism trace pairing rather than arbitrary ambient
data.** -/
noncomputable def toPerfectRestrictionData :
    PerfectRestrictionData R (Module.End R M) where
  summand := D.g
  ambientPairing := endomorphismTracePairingEquiv (R := R) (M := M)
  restrictedPairing := D.restrictedTraceEquiv
  restriction_compatibility := D.restriction_compatibility

/-- **Canonical projection to `g` derived from restricted trace perfectness in
Proposition `prop:lie-recovery`.** -/
noncomputable def summandProjection : Module.End R M →ₗ[R] D.g :=
  D.toPerfectRestrictionData.summandProjection

/-- **Trace-orthogonal complement of `g` in Proposition
`prop:lie-recovery`.** -/
noncomputable def orthogonalComplement : Submodule R (Module.End R M) :=
  D.toPerfectRestrictionData.orthogonalComplement

/-- **Trace-derived direct-summand package in Proposition
`prop:lie-recovery`.** -/
noncomputable def toDirectSummandData : DirectSummandData R (Module.End R M) :=
  D.toPerfectRestrictionData.toDirectSummandData

/-- **Trace-derived ambient projector `π₀` in Proposition
`prop:lie-recovery`.** -/
noncomputable def projector : Module.End R M →ₗ[R] Module.End R M :=
  D.toDirectSummandData.projector

end EndTraceRestrictionData

/-- **Distinct actual-trace restriction and Killing inputs for Proposition
`prop:lie-recovery`.**  The restricted trace equivalence derives `π₀`; the
logically separate `killingEquiv` derives `B` and `Bstar`. -/
structure EndTraceKillingOperatorData where
  traceRestriction : EndTraceRestrictionData R M
  killingEquiv : traceRestriction.g ≃ₗ[R]
    Module.Dual R traceRestriction.g

namespace EndTraceKillingOperatorData

variable {R M} (D : EndTraceKillingOperatorData R M)

/-- **Existing abstract trace/Killing package specialized to the actual trace
pairing in Proposition `prop:lie-recovery`.** -/
noncomputable def toTraceKillingOperatorData :
    TraceKillingOperatorData R (Module.End R M) where
  traceRestriction := D.traceRestriction.toPerfectRestrictionData
  killingEquiv := D.killingEquiv

/-- **Derived operator package from actual trace and distinct Killing inputs in
Proposition `prop:lie-recovery`.** -/
noncomputable def toDerivedOperatorTensorData :
    DerivedOperatorTensorData R (Module.End R M) :=
  D.toTraceKillingOperatorData.toDerivedOperatorTensorData

/-- **Actual-trace-derived projector `π₀` in Proposition
`prop:lie-recovery`.** -/
noncomputable def projector : Module.End R M →ₗ[R] Module.End R M :=
  D.toTraceKillingOperatorData.projector

/-- **Killing operator `B`, distinct from the trace pairing, in Proposition
`prop:lie-recovery`.** -/
noncomputable def B : Module.End R M →ₗ[R] Module.Dual R (Module.End R M) :=
  D.toTraceKillingOperatorData.B

/-- **Inverse Killing operator `Bstar` in Proposition
`prop:lie-recovery`.** -/
noncomputable def Bstar : Module.Dual R (Module.End R M) →ₗ[R] Module.End R M :=
  D.toTraceKillingOperatorData.Bstar

end EndTraceKillingOperatorData

/-- **First algebraic paragraph of Proposition `prop:lie-recovery` for finite
free `M`, with the ambient pairing now the actual canonical trace pairing.**
The theorem derives the orthogonal direct sum, projector image/kernel, and the
`Bstar B` and `B Bstar` identities.  It makes no reductivity or mixed-tensor
realization claim. -/
theorem finite_free_end_trace_and_killing_give_first_lie_recovery_paragraph
    (D : EndTraceKillingOperatorData R M) :
    IsCompl D.traceRestriction.g D.traceRestriction.orthogonalComplement ∧
      LinearMap.range D.projector = D.traceRestriction.g ∧
      LinearMap.ker D.projector = D.traceRestriction.orthogonalComplement ∧
      D.Bstar.comp D.B = D.projector ∧
      D.B.comp D.Bstar =
        D.toDerivedOperatorTensorData.directSummand.projector.dualMap := by
  exact trace_and_killing_perfect_give_first_lie_recovery_paragraph
    D.toTraceKillingOperatorData
