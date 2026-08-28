# Integral tensor-invariance base-ring audit

## Scope and conclusion

Starting from `targetLie_le_derivedOperatorFamily_stabilizerLie`, the complete
carrier/action/Lie-invariance dependency cone now compiles over `CommRing R`.
No reducedness, faithful flatness, DVR, localization, or prime hypothesis is
used in this core.  The field-valued tangent, cotangent, and Hodge comparison
modules remain outside this generalization.

## Mathlib API probes

`RequestProject/Scratch/IntegralTensorInvarianceBaseRingAPIAudit.lean` checks
the requested interfaces.  In the installed Mathlib version:

* `TensorProduct`, `PiTensorProduct`, `Module.Dual`, `LinearMap.dualMap`, Lie
  algebras, Lie subalgebras, Lie homomorphisms, and adjoint actions work over
  commutative rings in this cone.
* `LinearMap.trace` on finite free modules and `LinearMap.trace_mul_comm` compile
  over a commutative ring.  No field or extra projectivity hypothesis is needed
  beyond the finite-free instances used here.
* `killingForm R L` compiles with `CommRing R`, `LieRing L`, `LieAlgebra R L`,
  `Module.Free R L`, and `Module.Finite R L`.
* `dualTensorHomEquiv`, `Module.evalEquiv`, and
  `TensorProduct.dualDistribEquiv` require the expected finite-free hypotheses,
  not a field.
* The tensor and mixed-tensor Lie bracket proofs require no field.
* `MixedTensorFamily.infinitesimalStabilizerLie` is ring-general.  Its prior
  field restriction came from importing the larger quotient/tangent API.

## Assumption classification in the dependency cone

| File / layer | Prior field assumption | Classification | Resolution |
|---|---|---|---|
| `TensorPowerInfinitesimalAction` | tensor-slot and dual actions | entirely accidental | changed to `CommRing` |
| `MixedTensorInfinitesimalAction` | mixed Leibniz action | entirely accidental | changed to `CommRing` |
| `EndomorphismAdjointAction` | commutator and dual commutator | entirely accidental | changed to `CommRing` |
| `HomInfinitesimalAction` | Hom action and three operators | entirely accidental | changed to `CommRing` |
| finite-free Hom/tensor and reflexivity compatibility | canonical equivalences | entirely accidental | changed to `CommRing` |
| endomorphism/four-factor/tensor-square compatibility | naturality identities | entirely accidental | changed to `CommRing` |
| ambient, tensor-power, and mixed-tensor Lie actions | bracket identities | entirely accidental | changed to `CommRing` |
| `EndomorphismTraceAdjointInvariance` | cyclic trace identity | entirely accidental | changed to `CommRing` |
| `ActualKillingForm` | Mathlib trace-of-adjoint form | entirely accidental | changed to `CommRing` |
| raw mixed-tensor common-kernel definitions | imported field-only quotient API | needed only by an imported theorem whose stronger hypothesis can be removed from the core | split into ring-general `Verified/RawTensorActionFamilyCore.lean`; quotient continuation remains field-valued |
| `MixedTensorLieStabilizer` | Lie closure of common kernel | entirely accidental after split | changed to `CommRing` |
| derived carrier compatibility and perfect-form package | operator transport/perfect forms | entirely accidental | changed to `CommRing` |
| derived admissible invariance | final inclusion | entirely accidental | changed to `CommRing` |
| quotient tangent, cotangent, dimensions, and Hodge comparison | vector-space geometry | outside the integral dependency cone | deliberately unchanged |

The inspected declarations in all files named by the task now have ring-general
signatures where they lie in the core.  `RawTensorActionFamily.lean` retains
only the field-valued quotient continuation, while its common-kernel portion is
available over rings from `RawTensorActionFamilyCore.lean`.

## Result

For every commutative base ring `R`, finite-free `M`, and finite-free Lie
subalgebra `g ⊆ End_R(M)`, if the canonical restricted trace form and Mathlib's
actual Killing form are perfect, then `g` fixes the projector `π₀`, the Killing
operator `B`, its inverse `B*`, and all three corresponding degree-four mixed
tensors.  This is forward invariance only.  It makes no reductivity,
schematic-closure, root-space, or group reconstruction claim.

## Remaining source obligations

Still open are source-specific perfectness/integrality at the allowed primes,
root-`sl₂` nilpotence, integral truncated exponentials, split root and torus
subgroup reconstruction after strict henselization, smooth reductivity, and
schematic-closure equality.
