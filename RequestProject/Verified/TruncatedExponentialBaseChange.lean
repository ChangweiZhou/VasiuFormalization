import RequestProject.Verified.TruncatedExponential
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Scalar extension of integral truncated exponentials

This file formalizes the base-change naturality implicit in the sentence
“the truncated exponential ... realizes the root subgroup” in the proof of
Proposition `prop:lie-recovery`, §3.2 of
`Vasiu_integral_models_streamlined.tex`.  It proves that the integral
polynomial commutes with extension from a commutative base ring to an arbitrary
commutative algebra.
-/

namespace VasiuICM

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M]

/-- **Scalar-extended factorial units for Proposition `prop:lie-recovery`,
§3.2.**  The small factorials that are units over the source ring remain units
over every commutative source algebra. -/
def factorialUnitsBaseChange {p : ℕ}
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R)) :
    ∀ i < p, IsUnit ((i.factorial : ℕ) : A) := by
  intro i hi
  have h := (hfac i hi).map (algebraMap R A)
  simpa using! h

/-- **Base change of inverse-factorial coefficients in Proposition
`prop:lie-recovery`, §3.2.**  The canonical coefficient `(i!)⁻¹` maps to the
canonical inverse coefficient after scalar extension. -/
theorem algebraMap_factorialInverseCoefficient {p : ℕ}
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R)) (i : Fin p) :
    algebraMap R A (factorialInverseCoefficient hfac i) =
      factorialInverseCoefficient (factorialUnitsBaseChange hfac) i := by
  unfold factorialInverseCoefficient factorialUnitsBaseChange
  let u : Rˣ := (hfac i i.isLt).unit
  let v : Aˣ := (IsUnit.map (algebraMap R A) (hfac i i.isLt)).unit
  have hu : (u : R) = (↑(↑i) : ℕ).factorial := (hfac i i.isLt).unit_spec
  have hv : (v : A) = (algebraMap R A) ((↑(↑i) : ℕ).factorial) :=
    (IsUnit.map (algebraMap R A) (hfac i i.isLt)).unit_spec
  -- We have u and v as the units, and want to prove: (algebraMap R A) ↑(u⁻¹) = ↑(v⁻¹)
  have h1 : (algebraMap R A) ↑(u⁻¹) * (v : A) = 1 := by
    rw [hv, ← map_mul, ← hu]
    simp [Units.inv_mul u]
  have hv_inv : v⁻¹ = (factorialUnitsBaseChange hfac i i.isLt).unit⁻¹ := by
    apply Units.ext
    simp [hv]
  have h2 : (↑(v⁻¹) : A) * (v : A) = 1 := Units.inv_mul v
  have eq : (v : A) * (algebraMap R A) ↑(u⁻¹) = (v : A) * ↑(v⁻¹) := by
    rw [mul_comm, h1, mul_comm, h2]
  calc (algebraMap R A) ↑((hfac i i.isLt).unit⁻¹)
      = (algebraMap R A) ↑(u⁻¹) := rfl
    _ = 1 * (algebraMap R A) ↑(u⁻¹) := by simp
    _ = (↑(v⁻¹) * (v : A)) * (algebraMap R A) ↑(u⁻¹) := by rw [h2]
    _ = ↑(v⁻¹) * ((v : A) * (algebraMap R A) ↑(u⁻¹)) := by rw [mul_assoc]
    _ = ↑(v⁻¹) * ((v : A) * ↑(v⁻¹)) := by rw [eq]
    _ = ↑(v⁻¹) * (1 : A) := by rw [← Units.mul_inv v]
    _ = ↑(v⁻¹) := by simp
  rw [hv_inv]

/-- **Base-change naturality of the truncated exponential in Proposition
`prop:lie-recovery`, §3.2.**  Applying the polynomial and then extending
scalars is the same as extending the endomorphism and applying the polynomial
with the transported factorial units. -/
theorem baseChange_truncatedExp {p : ℕ}
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Module.End R M) :
    LinearMap.baseChange A (truncatedExp p hfac X) =
      truncatedExp p (factorialUnitsBaseChange hfac)
        (LinearMap.baseChange A X) := by
  ext x
  simp [truncatedExp]
  rw [TensorProduct.tmul_sum]
  rw [Finset.sum_congr rfl]
  intro a ha
  simp
  set n := a.val
  -- Need to show: factorialInverseCoefficient hfac a • 1 ⊗ₜ[R] (X ^ ↑a) x =
  --     factorialInverseCoefficient (factorialUnitsBaseChange hfac) a • (LinearMap.baseChange A X ^ ↑a) (1 ⊗ₜ[R] x)
  -- Step 1: r • t = (algebraMap R A r) • t
  have step1 : (factorialInverseCoefficient hfac a : R) • TensorProduct.mk R A M 1 (X^[n] x) =
      (algebraMap R A (factorialInverseCoefficient hfac a)) • TensorProduct.mk R A M 1 (X^[n] x) := by
    simp
  -- Step 0: Define Y as the base-changed endomorphism
  let Y : Module.End A (TensorProduct R A M) := LinearMap.baseChange A X
  -- Step 2: Y^n (1 ⊗ x) = 1 ⊗ (X^n x)
  have step2 : ∀ k : ℕ, Y^[k] (1 ⊗ₜ[R] x : TensorProduct R A M) = (1 ⊗ₜ[R] (X ^ k) x : TensorProduct R A M) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [Function.iterate_succ', Function.comp_apply]
      rw [ih]
      rw [LinearMap.baseChange_tmul]
      rw [pow_succ']
      rfl
  show _ = factorialInverseCoefficient _ a • (Y ^ n) (1 ⊗ₜ[R] x)
  have h : (Y ^ n : Module.End A (TensorProduct R A M)) = Y^[n] := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [pow_succ', Function.iterate_succ']
      rw [← ih]
      rfl
  have hx : ∀ m : M, (X ^ n) m = X^[n] m := by
    have : ∀ k m, (X ^ k) m = X^[k] m := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk => simp [pow_succ, ihk]
    exact this n
  rw [h, step2 n]
  simp only [hx]
  change factorialInverseCoefficient hfac a • TensorProduct.mk R A M 1 (X^[n] x) = _
  rw [step1]
  congr 1
  exact algebraMap_factorialInverseCoefficient hfac a

/-- **Base change of scalar-direction truncated exponentials in Proposition
`prop:lie-recovery`, §3.2.**  Both the parameter and root operator extend
canonically. -/
theorem baseChange_truncatedExp_smul {p : ℕ}
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Module.End R M) (t : R) :
    LinearMap.baseChange A (truncatedExp p hfac (t • X)) =
      truncatedExp p (factorialUnitsBaseChange hfac)
        (algebraMap R A t • LinearMap.baseChange A X) := by
  rw [baseChange_truncatedExp]
  congr 1
  rw [LinearMap.baseChange_smul]
  apply LinearMap.ext
  intro z
  change t • (LinearMap.baseChange A X) z =
    algebraMap R A t • (LinearMap.baseChange A X) z
  exact (IsScalarTower.algebraMap_smul A t ((LinearMap.baseChange A X) z)).symm

end VasiuICM
