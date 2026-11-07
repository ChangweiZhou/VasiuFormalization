import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
UNCOMPILED SOURCE-ONLY DONOR CONSUMERS. No Lean process was run for this file.
No new project definition is needed: compose the two existing Mathlib equivalences.
This file does not assert a result about an actual Vasiu coordinate map.
-/

noncomputable section
open scoped TensorProduct BigOperators

universe uA uI uT
variable {A : Type uA} [CommRing A]
  {I : Type uI} [AddCommGroup I] [Module A I]
  {T : Type uT} [AddCommGroup T] [Module A T]
  {r : ℕ} (b : Module.Basis (Fin r) A T)

-- Full native type, with independent universes and no extra hypothesis on I.
example : (Fin r → I) ≃ₗ[A] I ⊗[A] T :=
  (Finsupp.linearEquivFunOnFinite A I (Fin r)).symm.trans
    (TensorProduct.equivFinsuppOfBasisRight (M := I) b).symm

-- The existing donor body, rather than a new implementation.
example :
    TensorProduct.equivFinsuppOfBasisRight (M := I) b =
      (LinearEquiv.lTensor I b.repr).trans
        (TensorProduct.finsuppScalarRight A A I (Fin r)) := rfl

-- The requested forward finite sum, obtained from the donor's existing inverse.
example (i : Fin r → I) :
    ((Finsupp.linearEquivFunOnFinite A I (Fin r)).symm.trans
      (TensorProduct.equivFinsuppOfBasisRight (M := I) b).symm) i =
      ∑ j : Fin r, i j ⊗ₜ[A] b j := by
  change (TensorProduct.equivFinsuppOfBasisRight (M := I) b).symm
    ((Finsupp.linearEquivFunOnFinite A I (Fin r)).symm i) = _
  rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply]
  exact Finsupp.sum_fintype _ _ (fun j => by simp only [TensorProduct.zero_tmul])

-- Literal inverse function: the donor's Finsupp coerced to a function.
example (z : I ⊗[A] T) :
    ((Finsupp.linearEquivFunOnFinite A I (Fin r)).symm.trans
      (TensorProduct.equivFinsuppOfBasisRight (M := I) b).symm).symm z =
      fun j => TensorProduct.equivFinsuppOfBasisRight b z j := rfl

-- Inverse coordinates are the given basis coordinate functionals on the right.
example (z : I ⊗[A] T) (j : Fin r) :
    ((Finsupp.linearEquivFunOnFinite A I (Fin r)).symm.trans
      (TensorProduct.equivFinsuppOfBasisRight (M := I) b).symm).symm z j =
      TensorProduct.rid A I ((b.coord j).lTensor I z) := by
  exact TensorProduct.equivFinsuppOfBasisRight_apply b z j

-- The inverse pure-tensor readback fixes the scalar-action orientation.
example (x : I) (t : T) (j : Fin r) :
    ((Finsupp.linearEquivFunOnFinite A I (Fin r)).symm.trans
      (TensorProduct.equivFinsuppOfBasisRight (M := I) b).symm).symm
        (x ⊗ₜ[A] t) j = b.repr t j • x := by
  exact TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply b x t j

-- Both inverse laws, the additive/scalar fields, and bijectivity are inherited.
example :
    let E : (Fin r → I) ≃ₗ[A] I ⊗[A] T :=
      (Finsupp.linearEquivFunOnFinite A I (Fin r)).symm.trans
        (TensorProduct.equivFinsuppOfBasisRight (M := I) b).symm
    (∀ i, E.symm (E i) = i) ∧
    (∀ z, E (E.symm z) = z) ∧
    (∀ i k, E (i + k) = E i + E k) ∧
    (∀ (a : A) i, E (a • i) = a • E i) ∧
    Function.Bijective E := by
  let E : (Fin r → I) ≃ₗ[A] I ⊗[A] T :=
    (Finsupp.linearEquivFunOnFinite A I (Fin r)).symm.trans
      (TensorProduct.equivFinsuppOfBasisRight (M := I) b).symm
  exact ⟨E.symm_apply_apply, E.apply_symm_apply, E.map_add, E.map_smul, E.bijective⟩

-- Explicit empty-rank type consumer: no positivity/nonempty premise is needed.
example (b₀ : Module.Basis (Fin 0) A T) : (Fin 0 → I) ≃ₗ[A] I ⊗[A] T :=
  (Finsupp.linearEquivFunOnFinite A I (Fin 0)).symm.trans
    (TensorProduct.equivFinsuppOfBasisRight (M := I) b₀).symm

-- Empty-rank forward readback is literally the empty sum.
example (b₀ : Module.Basis (Fin 0) A T) (i : Fin 0 → I) :
    ((Finsupp.linearEquivFunOnFinite A I (Fin 0)).symm.trans
      (TensorProduct.equivFinsuppOfBasisRight (M := I) b₀).symm) i = 0 := by
  change (TensorProduct.equivFinsuppOfBasisRight (M := I) b₀).symm
    ((Finsupp.linearEquivFunOnFinite A I (Fin 0)).symm i) = _
  rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply]
  simpa only [Finset.univ_eq_empty, Finset.sum_empty] using
    (Finsupp.sum_fintype ((Finsupp.linearEquivFunOnFinite A I (Fin 0)).symm i)
      (fun j x => x ⊗ₜ[A] b₀ j) (fun j => by simp only [TensorProduct.zero_tmul]))

set_option pp.universes true
set_option pp.fullNames true
set_option pp.explicit false
set_option pp.proofs true
set_option pp.maxSteps 100000

#check @TensorProduct.equivFinsuppOfBasisRight
#print TensorProduct.equivFinsuppOfBasisRight
#print axioms TensorProduct.equivFinsuppOfBasisRight
#check @TensorProduct.equivFinsuppOfBasisRight_symm_apply
#check @TensorProduct.equivFinsuppOfBasisRight_apply
#check @TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply
#check @Finsupp.linearEquivFunOnFinite
#print Finsupp.linearEquivFunOnFinite
#print axioms Finsupp.linearEquivFunOnFinite
#check @Finsupp.sum_fintype
