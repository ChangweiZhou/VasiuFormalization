import RequestProject.Verified.ExtendedPerfectPairing

/-!
# Conditional operator-level tensor data for Lie recovery

This module packages precisely the pure-module consequences used at the start
of Proposition `prop:lie-recovery` of `Vasiu_integral_models_streamlined.tex`.
Here `E = End_R(M)`, the summand is `𝔤_R`, the projector is `π₀`, `B` is the
supplied perfect Killing-form equivalence on `𝔤_R` extended by zero, and `B*`
is its inverse extended by zero on the dual complement.

These are operators only.  No mixed-tensor realization or reductivity result is
asserted.
-/

universe uR uE

/-- **Operator-level input for Proposition `prop:lie-recovery`.**  The field
`killingEquiv` is supplied geometric input: it is intended to be the source's
perfect Killing-form equivalence on `𝔤_R`; this structure does not prove that
it is the Killing form or that such an equivalence exists. -/
structure DerivedOperatorTensorData (R : Type uR) (E : Type uE) [CommRing R]
    [AddCommGroup E] [Module R E] where
  directSummand : DirectSummandData R E
  killingEquiv : directSummand.summand ≃ₗ[R]
    Module.Dual R directSummand.summand

namespace DerivedOperatorTensorData

variable {R : Type uR} {E : Type uE} [CommRing R]
  [AddCommGroup E] [Module R E] (D : DerivedOperatorTensorData R E)

/-- Pairing package underlying the operator-level data in Proposition
`prop:lie-recovery`. -/
noncomputable def pairingData : ExtendedPerfectPairingData R E where
  directSummand := D.directSummand
  pairingEquiv := D.killingEquiv

/-- **The integral direct-summand projector `π₀` in Proposition
`prop:lie-recovery`.** -/
noncomputable def projector : E →ₗ[R] E := D.directSummand.projector

/-- **The supplied perfect Killing pairing, extended by zero, in Proposition
`prop:lie-recovery`.** -/
noncomputable def B : E →ₗ[R] Module.Dual R E := D.pairingData.B

/-- **The inverse supplied perfect Killing pairing, extended by zero, in
Proposition `prop:lie-recovery`.** -/
noncomputable def Bstar : Module.Dual R E →ₗ[R] E := D.pairingData.Bstar

/-- **The image of `π₀` is the direct summand `𝔤_R`, as used in Proposition
`prop:lie-recovery`.** -/
theorem projector_image_is_direct_summand :
    LinearMap.range D.projector = D.directSummand.summand := by
  exact D.directSummand.range_projector

/-- **The supplied Killing-pairing restriction on `𝔤_R` is perfect, the input
used in Proposition `prop:lie-recovery`.** -/
noncomputable def killing_restriction_is_perfect :
    D.directSummand.summand ≃ₗ[R] Module.Dual R D.directSummand.summand :=
  D.killingEquiv

/-- **Identity `B* B = π₀` in the first paragraph of Proposition
`prop:lie-recovery`.** -/
theorem Bstar_B_eq_projector : D.Bstar.comp D.B = D.projector := by
  exact D.pairingData.Bstar_comp_B

/-- **Identity `B B* = π₀^∨` in the first paragraph of Proposition
`prop:lie-recovery`.** -/
theorem B_Bstar_eq_dualProjector :
    D.B.comp D.Bstar = D.directSummand.dualProjector := by
  exact D.pairingData.B_comp_Bstar

/-- **Narrow source-facing compatibility theorem for the first algebraic
paragraph of Proposition `prop:lie-recovery`.**  If the source supplies the
direct summand `𝔤_R` and its perfect Killing equivalence, the constructed
operators satisfy the two exact inverse identities.  This theorem makes no
claim of integral reductivity, smoothness, or schematic-closure equality. -/
theorem source_lie_recovery_first_paragraph :
    D.Bstar.comp D.B = D.projector ∧
      D.B.comp D.Bstar = D.directSummand.dualProjector :=
  ⟨D.Bstar_B_eq_projector, D.B_Bstar_eq_dualProjector⟩

end DerivedOperatorTensorData
