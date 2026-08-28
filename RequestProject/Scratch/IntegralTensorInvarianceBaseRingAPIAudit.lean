import RequestProject.Conditional.IntegralAdmissibleBaseTensorInvariance

/-!
Compilation probes for the base-ring audit of Proposition `prop:lie-recovery`
and Definition `def:admissible-tensors` in the source.  These checks pin the
library interfaces used by the integral tensor-invariance dependency cone.
-/

#check TensorProduct
#check PiTensorProduct
#check Module.Dual
#check LinearMap.dualMap
#check LinearMap.trace
#check LinearMap.trace_mul_comm
#check dualTensorHomEquiv
#check Module.evalEquiv
#check TensorProduct.dualDistribEquiv
#check LieAlgebra
#check LieSubalgebra
#check LieHom
#check LieAlgebra.ad
#check killingForm
#check LieModule.traceForm_lieInvariant
#check LieModule.traceForm_apply_lie_apply'
#check LieSubalgebra.le_def

universe uR uM uL

section RingProbes
variable (R : Type uR) [CommRing R]
variable (M : Type uM) [AddCommGroup M] [Module R M]
  [Module.Free R M] [Module.Finite R M]
variable (L : Type uL) [LieRing L] [LieAlgebra R L]
  [Module.Free R L] [Module.Finite R L]

#check LinearMap.trace R M
#check LinearMap.trace_mul_comm R
#check Module.evalEquiv R M
#check killingForm R L
#check actualKillingForm R L
#check endomorphismTracePairing_ad_invariant R M
#check targetLie_le_derivedOperatorFamily_stabilizerLie R M
end RingProbes

section FieldRegression
variable (K : Type uR) [Field K]
variable (V : Type uM) [AddCommGroup V] [Module K V]
  [Module.Free K V] [Module.Finite K V]
example (D : EndLieTraceKillingData K V) :=
  targetLie_le_derivedOperatorFamily_stabilizerLie K V D
end FieldRegression
