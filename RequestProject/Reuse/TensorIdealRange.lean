import Mathlib.LinearAlgebra.TensorProduct.RightExactness
noncomputable section
open TensorProduct
namespace VasiuICM
universe uR uS uP
variable (R : Type uR) (S : Type uS) [CommRing R] [CommRing S] [Algebra R S]
  (P : Type uP) [AddCommGroup P] [Module R P] (I : Ideal S)
/-- The coefficient-ideal tensor image is the actual ideal multiple, without flatness. -/
theorem tensorIdealRange :
    LinearMap.range ((I.restrictScalars R).subtype.rTensor P) =
      (I • (⊤ : Submodule S (S ⊗[R] P))).restrictScalars R := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]; exact Submodule.zero_mem _
    | tmul a x =>
      change (a : S) ⊗ₜ[R] x ∈ I • (⊤ : Submodule S (S ⊗[R] P))
      have h : (a : S) • ((1 : S) ⊗ₜ[R] x) ∈ I • (⊤ : Submodule S (S ⊗[R] P)) :=
        Submodule.smul_mem_smul a.property
        (show (1 : S) ⊗ₜ[R] x ∈ (⊤ : Submodule S (S ⊗[R] P)) from Submodule.mem_top)
      simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using! h
    | add x y hx hy => simpa only [map_add] using! Submodule.add_mem _ hx hy
  · intro z hz
    change z ∈ I • (⊤ : Submodule S (S ⊗[R] P)) at hz
    refine Submodule.smul_induction_on hz ?_ ?_
    · intro a ha y hy
      clear hy
      induction y using TensorProduct.induction_on with
      | zero => simp only [smul_zero]; exact Submodule.zero_mem _
      | tmul s x =>
        refine ⟨(⟨a * s, I.mul_mem_right s ha⟩ : I.restrictScalars R) ⊗ₜ[R] x, ?_⟩
        simp only [LinearMap.rTensor_tmul, Submodule.subtype_apply,
          TensorProduct.smul_tmul', smul_eq_mul]
      | add x y hx hy => simpa only [smul_add] using!
          Submodule.add_mem _ hx hy
    · intro x y hx hy
      exact Submodule.add_mem _ hx hy
end VasiuICM
