import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.Ideal.Over

/-!
Whole finite-free algebra trace commutes with an arbitrary ideal quotient.
New narrow adapter of pinned native tensor/trace APIs (mathlib
8f9d9cff6bd728b17a24e163c9402775d9e6a365).
No field, local, reduced, branch, quotient-comparison, or flat-base hypothesis.
New adapter; focused verification recorded separately.
-/
noncomputable section
open scoped TensorProduct
namespace VasiuICM

variable (R B : Type*) [CommRing R] [CommRing B] [Algebra R B]

/-- The actual quotient algebra is the actual base change, with quotient base on the left. -/
def quotientAlgebraBaseChangeEquiv (I : Ideal R) :
    (B ⧸ I.map (algebraMap R B)) ≃ₐ[R ⧸ I] (R ⧸ I) ⊗[R] B := by
  let e : (B ⧸ I.map (algebraMap R B)) ≃+* (R ⧸ I) ⊗[R] B :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).toRingEquiv.trans
      (Algebra.TensorProduct.comm R B (R ⧸ I)).toRingEquiv
  refine (AlgEquiv.ofCommutes (e) (?_))
  intro q
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [Ideal.Quotient.algebraMap_quotient_map_quotient]
  change (1 : R ⧸ I) ⊗ₜ[R] algebraMap R B r =
    (Ideal.Quotient.mk I r) ⊗ₜ[R] (1 : B)
  simp [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul]
  have h : r • (1 : R ⧸ I) = Ideal.Quotient.mk I r := by
    change algebraMap R (R ⧸ I) r * 1 = Ideal.Quotient.mk I r
    exact mul_one _
  exact congrArg (fun z : R ⧸ I => z ⊗ₜ[R] (1 : B)) h

@[simp] theorem quotientAlgebraBaseChangeEquiv_mk (I : Ideal R) (b : B) :
    quotientAlgebraBaseChangeEquiv R B I
        (Ideal.Quotient.mk (I.map (algebraMap R B)) b) =
      (1 : R ⧸ I) ⊗ₜ[R] b := rfl

theorem quotientAlgebra_finite_free [Module.Free R B] [Module.Finite R B]
    (I : Ideal R) :
    Module.Finite (R ⧸ I) (B ⧸ I.map (algebraMap R B)) ∧
    Module.Free (R ⧸ I) (B ⧸ I.map (algebraMap R B)) := by
  let e := (quotientAlgebraBaseChangeEquiv R B I).toLinearEquiv.symm
  exact ⟨Module.Finite.equiv e, Module.Free.of_equiv e⟩

/-- Actual algebra trace reduction for every ideal, including arbitrary parameter powers. -/
theorem trace_quotient_arbitraryIdeal [Module.Free R B] [Module.Finite R B]
    (I : Ideal R) (b : B) :
    Algebra.trace (R ⧸ I) (B ⧸ I.map (algebraMap R B))
        (Ideal.Quotient.mk (I.map (algebraMap R B)) b) =
      Ideal.Quotient.mk I (Algebra.trace R B b) := by
  let e := quotientAlgebraBaseChangeEquiv R B I
  rw [← Algebra.trace_eq_of_algEquiv e,
    quotientAlgebraBaseChangeEquiv_mk, Algebra.trace_apply,
    ← Algebra.baseChange_lmul, LinearMap.trace_baseChange]
  rfl

theorem trace_quotient_parameterPower [Module.Free R B] [Module.Finite R B]
    (r : R) (N : ℕ) (b : B) :
    Algebra.trace (R ⧸ (Ideal.span {r}) ^ (N + 1))
        (B ⧸ ((Ideal.span {r}) ^ (N + 1)).map (algebraMap R B))
        (Ideal.Quotient.mk (((Ideal.span {r}) ^ (N + 1)).map (algebraMap R B)) b) =
      Ideal.Quotient.mk ((Ideal.span {r}) ^ (N + 1)) (Algebra.trace R B b) :=
  trace_quotient_arbitraryIdeal R B _ b

end VasiuICM


#print axioms VasiuICM.quotientAlgebra_finite_free
#print axioms VasiuICM.trace_quotient_arbitraryIdeal
#print axioms VasiuICM.trace_quotient_parameterPower
