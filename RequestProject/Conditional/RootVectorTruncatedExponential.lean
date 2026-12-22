import RequestProject.Verified.TruncatedExponential

/-!
# Conditional root-vector truncated exponential

This file packages exactly the algebraic root-vector conclusion used in the
proof of Proposition `prop:lie-recovery`, §3.2 of
`Vasiu_integral_models_streamlined.tex`.  It assumes the root-vector
nilpotence and the small-factorial units; it does not construct Chevalley root
spaces, a root subgroup scheme, or a reductive schematic closure.
-/

namespace VasiuICM

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- **Root-vector nilpotence data for Proposition `prop:lie-recovery`, §3.2.**
This records precisely the prime, integral factorial denominators, root-vector
endomorphism, and `p`-nilpotence needed by the truncated-exponential argument.
It does not assert that the endomorphism comes from a Chevalley root space. -/
structure RootVectorNilpotenceData where
  p : ℕ
  pPrime : Nat.Prime p
  factorialUnits : ∀ i < p, IsUnit ((i.factorial : ℕ) : R)
  rootVector : Module.End R M
  rootVector_pow_p : rootVector ^ p = 0

namespace RootVectorNilpotenceData

/-- **Integral additive root-vector family in Proposition `prop:lie-recovery`,
§3.2.**  This is the endomorphism-valued map `t ↦ exp_<p(tX)`. -/
noncomputable def rootOneParameter (D : RootVectorNilpotenceData R M) :
    R → Module.End R M := fun t =>
  truncatedExp D.p D.factorialUnits (t • D.rootVector)

/-- **Identity value of the root-vector family in Proposition
`prop:lie-recovery`, §3.2.** -/
@[simp] theorem rootOneParameter_zero (D : RootVectorNilpotenceData R M) :
    rootOneParameter R M D 0 = 1 := by
  simp [rootOneParameter, truncatedExp_zero D.pPrime.pos]

/-- **Additive one-parameter law in Proposition `prop:lie-recovery`, §3.2.**
This is the verified algebraic conclusion `exp_<p(sX) exp_<p(tX) =
exp_<p((s+t)X)`, derived only from `X^p=0` and factorial units. -/
theorem rootOneParameter_add (D : RootVectorNilpotenceData R M) (s t : R) :
    rootOneParameter R M D s * rootOneParameter R M D t = rootOneParameter R M D (s + t) := by
  exact truncatedExp_smul_mul_truncatedExp_smul D.factorialUnits D.rootVector
    D.rootVector_pow_p s t

/-- **Invertibility of each root-vector exponential in Proposition
`prop:lie-recovery`, §3.2.** -/
theorem rootOneParameter_isUnit (D : RootVectorNilpotenceData R M) (t : R) :
    IsUnit (rootOneParameter R M D t) := by
  apply truncatedExp_isUnit D.pPrime.pos D.factorialUnits
  rw [smul_pow_end, D.rootVector_pow_p, smul_zero]

/-- **Explicit inverse formula in Proposition `prop:lie-recovery`, §3.2.**
The inverse of the parameter-`t` endomorphism is the parameter-`-t`
endomorphism. -/
theorem rootOneParameter_inverse (D : RootVectorNilpotenceData R M) (t : R) :
    rootOneParameter R M D t * rootOneParameter R M D (-t) = 1 ∧
      rootOneParameter R M D (-t) * rootOneParameter R M D t = 1 := by
  constructor
  · simpa using! rootOneParameter_add R M D t (-t)
  · simpa using! rootOneParameter_add R M D (-t) t

end RootVectorNilpotenceData
end VasiuICM
