import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import RequestProject.Conditional.DerivedAdmissibleTensorInvariance

/-!
# Integral-base wrapper for the three admissible tensors

This is the narrow source-context wrapper for Proposition `prop:lie-recovery`
and Definition `def:admissible-tensors` of `Vasiu_integral_models_streamlined.tex`.
Faithful flatness, reducedness, and the DVR base are recorded because they are
needed by the later schematic-closure argument; the tensor-invariance proof
itself uses only the commutative `R`-algebra and perfect-form data.
-/

open VasiuICM

-- Mathlib v4.31: the commutator Lie ring on an associative ring is no longer a global instance.
attribute [local instance 100] LieRing.ofAssociativeRing

universe uO uR uM

noncomputable section

variable (O : Type uO) (R : Type uR) (M : Type uM)
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CommRing R] [Algebra O R] [IsReduced R]
  [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]

/-- **Historical over-parameterized wrapper for forward tensor invariance in
Proposition `prop:lie-recovery`.**  The faithful-flatness, reducedness, and DVR
context is extraneous to this conclusion.  Use
`targetLie_le_degreeFourTensorStabilizer_of_perfectForms`, whose statement
shows the true minimal input. -/
@[deprecated targetLie_le_degreeFourTensorStabilizer_of_perfectForms (since := "2026-07-31")]
theorem integral_targetLie_le_degreeFourTensorStabilizerLie
    (_hff : (algebraMap O R).FaithfullyFlat)
    (D : EndLieTraceKillingData R M) :
    D.g ≤
      (DerivedOperatorMixedTensors.family D.toOperatorData).infinitesimalStabilizerLie
        (standardAmbientLieRepresentation R M) :=
  targetLie_le_derivedOperatorFamily_stabilizerLie R M D

end
