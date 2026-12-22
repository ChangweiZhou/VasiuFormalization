import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Descent of endomorphism nilpotence

This file formalizes the scalar-extension and lattice-descent step in the proof of
Proposition `prop:lie-recovery`, §3.2 of `Vasiu_integral_models_streamlined.tex`:
vanishing of a power after faithful extension of scalars implies vanishing before
extension.  The fraction-field specialization needs only torsion-freeness of the
lattice; finite freeness is supplied as a convenient corollary.
-/

namespace VasiuICM

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M]

/-- **Powers commute with scalar extension in Proposition `prop:lie-recovery`,
§3.2.**  This is the reusable polynomial compatibility underlying nilpotence
descent. -/
theorem baseChange_endomorphism_pow (X : Module.End R M) (n : ℕ) :
    LinearMap.baseChange A (X ^ n) = (LinearMap.baseChange A X) ^ n :=
  LinearMap.baseChange_pow R A M X n

/-- **Faithful scalar-extension descent in Proposition `prop:lie-recovery`,
§3.2.**  If the canonical map from the module to its scalar extension is
injective, nilpotence of the extended operator descends to the original
operator. -/
theorem endomorphism_pow_eq_zero_of_baseChange
    (hM : Function.Injective (TensorProduct.mk R A M 1))
    (X : Module.End R M) (n : ℕ)
    (hX : (LinearMap.baseChange A X) ^ n = 0) : X ^ n = 0 := by
  rw [← baseChange_endomorphism_pow (A := A) X n] at hX
  ext m
  apply hM
  simpa using! LinearMap.congr_fun hX (1 ⊗ₜ[R] m)

/-- **Faithfully-flat descent in Proposition `prop:lie-recovery`, §3.2.**
A faithfully flat commutative algebra detects every power-zero equality of
endomorphisms. -/
theorem endomorphism_pow_eq_zero_of_faithfullyFlat
    [Module.FaithfullyFlat R A] (X : Module.End R M) (n : ℕ)
    (hX : (LinearMap.baseChange A X) ^ n = 0) : X ^ n = 0 :=
  endomorphism_pow_eq_zero_of_baseChange
    (Module.FaithfullyFlat.tensorProduct_mk_injective M) X n hX

/-- **Fraction-field lattice descent in Proposition `prop:lie-recovery`,
§3.2.**  For a torsion-free module over an integral domain, extension to its
fraction field detects powers of endomorphisms. -/
theorem endomorphism_pow_eq_zero_of_fractionField
    {K : Type*} [Field K] [IsDomain R] [Algebra R K] [IsFractionRing R K]
    [Module.IsTorsionFree R M] (X : Module.End R M) (n : ℕ)
    (hX : (LinearMap.baseChange K X) ^ n = 0) : X ^ n = 0 := by
  apply endomorphism_pow_eq_zero_of_baseChange (A := K) _ X n hX
  rw [IsLocalizedModule.injective_iff_isRegular (nonZeroDivisors R)]
  intro c
  apply Module.IsTorsionFree.isSMulRegular
  rw [isRegular_iff_ne_zero]
  exact nonZeroDivisors.coe_ne_zero c

/-- **Finite-free lattice descent in Proposition `prop:lie-recovery`, §3.2.**
The source's finite free integral lattice is torsion-free, so fraction-field
nilpotence descends integrally. -/
theorem endomorphism_pow_eq_zero_of_fractionField_of_free
    {K : Type*} [Field K] [IsDomain R] [Algebra R K] [IsFractionRing R K]
    [Module.Free R M] (X : Module.End R M) (n : ℕ)
    (hX : (LinearMap.baseChange K X) ^ n = 0) : X ^ n = 0 :=
  endomorphism_pow_eq_zero_of_fractionField X n hX

end VasiuICM

#print axioms VasiuICM.baseChange_endomorphism_pow
#print axioms VasiuICM.endomorphism_pow_eq_zero_of_baseChange
#print axioms VasiuICM.endomorphism_pow_eq_zero_of_faithfullyFlat
#print axioms VasiuICM.endomorphism_pow_eq_zero_of_fractionField
#print axioms VasiuICM.endomorphism_pow_eq_zero_of_fractionField_of_free
