import RequestProject.Conditional.RootVectorTruncatedExponential
import RequestProject.Verified.TruncatedExponentialBaseChange

/-!
# Base-change naturality of the root-vector one-parameter family

This file advances the root-subgroup sentence in the proof of Proposition
`prop:lie-recovery`, §3.2 of `Vasiu_integral_models_streamlined.tex`.  It
constructs the same truncated-exponential family after every commutative scalar
extension and proves compatibility on parameters coming from the base ring.
It does not assert representability, a closed immersion, or identification
with a Chevalley root subgroup.
-/

namespace VasiuICM

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M]

namespace RootVectorNilpotenceData

/-- **Scalar extension of root-vector data in Proposition
`prop:lie-recovery`, §3.2.**  Nilpotence and all needed factorial units are
transported to the tensor-product module over an arbitrary commutative
`R`-algebra. -/
noncomputable def baseChange (D : RootVectorNilpotenceData R M) :
    RootVectorNilpotenceData A (TensorProduct R A M) where
  p := D.p
  pPrime := D.pPrime
  factorialUnits := factorialUnitsBaseChange D.factorialUnits
  rootVector := LinearMap.baseChange A D.rootVector
  rootVector_pow_p := by
    rw [← LinearMap.baseChange_pow, D.rootVector_pow_p,
      LinearMap.baseChange_zero]

/-- **Base-change compatibility of the root-vector family in Proposition
`prop:lie-recovery`, §3.2.**  For a parameter from the original ring, extending
`exp_<p(tX)` equals evaluating the scalar-extended family at the image of `t`. -/
theorem baseChange_rootOneParameter (D : RootVectorNilpotenceData R M)
    (t : R) :
    LinearMap.baseChange A (D.rootOneParameter R M t) =
      (D.baseChange (A := A)).rootOneParameter A (TensorProduct R A M)
        (algebraMap R A t) := by
  show LinearMap.baseChange A (truncatedExp D.p D.factorialUnits (t • D.rootVector)) =
    truncatedExp D.p (factorialUnitsBaseChange D.factorialUnits)
      (algebraMap R A t • LinearMap.baseChange A D.rootVector)
  exact baseChange_truncatedExp_smul D.factorialUnits D.rootVector t

/-- **Functorial additive law after scalar extension in Proposition
`prop:lie-recovery`, §3.2.**  The scalar-extended family satisfies the same
one-parameter group law for arbitrary parameters of the extension algebra. -/
theorem baseChange_rootOneParameter_add
    (D : RootVectorNilpotenceData R M) (s t : A) :
    (D.baseChange (A := A)).rootOneParameter A (TensorProduct R A M) s *
        (D.baseChange (A := A)).rootOneParameter A (TensorProduct R A M) t =
      (D.baseChange (A := A)).rootOneParameter A (TensorProduct R A M) (s + t) := by
  exact rootOneParameter_add A (TensorProduct R A M) (D.baseChange (A := A)) s t

/-- **Functorial inverse law after scalar extension in Proposition
`prop:lie-recovery`, §3.2.**  Parameter negation gives the two-sided inverse
over every commutative extension algebra. -/
theorem baseChange_rootOneParameter_inverse
    (D : RootVectorNilpotenceData R M) (t : A) :
    (D.baseChange (A := A)).rootOneParameter A (TensorProduct R A M) t *
          (D.baseChange (A := A)).rootOneParameter A (TensorProduct R A M) (-t) = 1 ∧
      (D.baseChange (A := A)).rootOneParameter A (TensorProduct R A M) (-t) *
          (D.baseChange (A := A)).rootOneParameter A (TensorProduct R A M) t = 1 := by
  exact rootOneParameter_inverse A (TensorProduct R A M) (D.baseChange (A := A)) t

end RootVectorNilpotenceData
end VasiuICM
