import RequestProject.Verified.RootStringNilpotence
import RequestProject.Conditional.RootVectorTruncatedExponential

/-!
# Bounded root strings to integral truncated exponentials

This file connects the verified bounded-filtration consequence of the
root-`sl₂` argument in Proposition `prop:lie-recovery`, §3.2 of
`Vasiu_integral_models_streamlined.tex`, to the existing truncated-exponential
package.  The constructor derives `X ^ p = 0`; callers do not resupply it.

The remaining source-facing boundary is the construction of
`RootStringFiltrationData` from an actual integral Chevalley/root-`sl₂`
representation.  No root subgroup scheme or reductive group is constructed.
-/

namespace VasiuICM

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- **Bounded-root-string constructor for Proposition `prop:lie-recovery`,
§3.2.**  A prime, the required factorial units, and a strict root-string
filtration produce `RootVectorNilpotenceData`; its `rootVector_pow_p` field is
proved from the filtration and is not a caller hypothesis. -/
noncomputable def RootStringFiltrationData.toRootVectorNilpotenceData
    (D : RootStringFiltrationData R M) (hp : Nat.Prime D.p)
    (hfac : ∀ i < D.p, IsUnit ((i.factorial : ℕ) : R)) :
    RootVectorNilpotenceData R M where
  p := D.p
  pPrime := hp
  factorialUnits := hfac
  rootVector := D.X
  rootVector_pow_p := D.pow_eq_zero_of_strictly_raises_filtration

namespace RootStringFiltrationData

variable (D : RootStringFiltrationData R M) (hp : Nat.Prime D.p)
  (hfac : ∀ i < D.p, IsUnit ((i.factorial : ℕ) : R))

/-- **Identity of the bounded-root-string exponential in Proposition
`prop:lie-recovery`, §3.2.** -/
@[simp] theorem rootOneParameter_zero_of_strictly_raises_filtration :
    (RootStringFiltrationData.toRootVectorNilpotenceData R M D hp hfac).rootOneParameter R M 0 = 1 := by
  exact RootVectorNilpotenceData.rootOneParameter_zero R M
    (RootStringFiltrationData.toRootVectorNilpotenceData R M D hp hfac)

/-- **Additive law for the bounded-root-string exponential in Proposition
`prop:lie-recovery`, §3.2.** -/
theorem rootOneParameter_add_of_strictly_raises_filtration (s t : R) :
    (RootStringFiltrationData.toRootVectorNilpotenceData R M D hp hfac).rootOneParameter R M s *
      (RootStringFiltrationData.toRootVectorNilpotenceData R M D hp hfac).rootOneParameter R M t =
        (RootStringFiltrationData.toRootVectorNilpotenceData R M D hp hfac).rootOneParameter R M (s + t) := by
  exact RootVectorNilpotenceData.rootOneParameter_add R M
    (RootStringFiltrationData.toRootVectorNilpotenceData R M D hp hfac) s t

/-- **Invertibility of the bounded-root-string exponential in Proposition
`prop:lie-recovery`, §3.2.** -/
theorem rootOneParameter_isUnit_of_strictly_raises_filtration (t : R) :
    IsUnit ((RootStringFiltrationData.toRootVectorNilpotenceData R M D hp hfac).rootOneParameter R M t) := by
  exact RootVectorNilpotenceData.rootOneParameter_isUnit R M
    (RootStringFiltrationData.toRootVectorNilpotenceData R M D hp hfac) t

/-- **Inverse law for the bounded-root-string exponential in Proposition
`prop:lie-recovery`, §3.2.** -/
theorem rootOneParameter_inverse_of_strictly_raises_filtration (t : R) :
    (RootStringFiltrationData.toRootVectorNilpotenceData R M D hp hfac).rootOneParameter R M t *
        (RootStringFiltrationData.toRootVectorNilpotenceData R M D hp hfac).rootOneParameter R M (-t) = 1 ∧
      (RootStringFiltrationData.toRootVectorNilpotenceData R M D hp hfac).rootOneParameter R M (-t) *
        (RootStringFiltrationData.toRootVectorNilpotenceData R M D hp hfac).rootOneParameter R M t = 1 := by
  exact RootVectorNilpotenceData.rootOneParameter_inverse R M
    (RootStringFiltrationData.toRootVectorNilpotenceData R M D hp hfac) t

end RootStringFiltrationData
end VasiuICM
