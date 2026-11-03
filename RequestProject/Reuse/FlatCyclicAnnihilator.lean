import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Ideal.Maps

noncomputable section
namespace VasiuICM
open TensorProduct
variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B]
variable (M : Type*) [AddCommGroup M] [Module A M]

/-- Exact annihilator of a cyclic element after flat scalar extension; no finite-generation premise. -/
theorem flat_cyclicAnnihilator_map (c : M) :
    Ideal.map (algebraMap A B) (LinearMap.ker (LinearMap.toSpanSingleton A M c)) =
      LinearMap.ker (LinearMap.toSpanSingleton B (B ⊗[A] M) ((1 : B) ⊗ₜ[A] c)) := by
  let f := LinearMap.toSpanSingleton A M c
  let I : Ideal A := LinearMap.ker f
  let l : (A ⧸ I) →ₗ[A] M := I.liftQ f le_rfl
  have hl : Function.Injective l :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' I f rfl)
  have ht := Module.Flat.lTensor_preserves_injective_linearMap (M := B) l hl
  let e := Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I
  have hi : Function.Injective (fun z => l.lTensor B (e z)) := ht.comp e.injective
  have hcomp (b : B) : l.lTensor B (e (Ideal.Quotient.mk (I.map (algebraMap A B)) b)) =
      b ⊗ₜ[A] c := by
    dsimp only [e]
    rw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk, LinearMap.lTensor_tmul]
    change b ⊗ₜ[A] (f 1) = b ⊗ₜ[A] c
    rw [LinearMap.toSpanSingleton_apply_one]
  ext b
  change b ∈ I.map (algebraMap A B) ↔ b • ((1 : B) ⊗ₜ[A] c) = 0
  calc
    b ∈ I.map (algebraMap A B) ↔ Ideal.Quotient.mk (I.map (algebraMap A B)) b = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.symm
    _ ↔ l.lTensor B (e (Ideal.Quotient.mk (I.map (algebraMap A B)) b)) = l.lTensor B (e 0) :=
      hi.eq_iff.symm
    _ ↔ b • ((1 : B) ⊗ₜ[A] c) = 0 := by
      rw [hcomp, map_zero, map_zero]
      simp only [smul_tmul', smul_eq_mul, mul_one]
end VasiuICM
#print axioms VasiuICM.flat_cyclicAnnihilator_map
