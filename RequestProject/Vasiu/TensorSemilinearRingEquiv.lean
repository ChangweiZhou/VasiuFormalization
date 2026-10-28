import Mathlib.RingTheory.TensorProduct.Basic

/-! Ring structure on the canonical tensor comparison induced by two
multiplicative semilinear equivalences over an actual base-ring isomorphism. -/
noncomputable section
universe u
open scoped TensorProduct
namespace VasiuICM
variable {R S A B C D : Type u}
variable [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing C] [CommRing D]
variable [Algebra R A] [Algebra R B] [Algebra S C] [Algebra S D]
variable {σ : R →+* S} {τ : S →+* R}
variable [RingHomInvPair σ τ] [RingHomInvPair τ σ]

def tensorSemilinearRingEquiv
    (f : A ≃ₛₗ[σ] C) (g : B ≃ₛₗ[σ] D)
    (hf : ∀ x y, f (x*y) = f x * f y)
    (hg : ∀ x y, g (x*y) = g x * g y) :
    A ⊗[R] B ≃+* C ⊗[S] D where
  toEquiv := (TensorProduct.congr f g).toEquiv
  map_add' := (TensorProduct.congr f g).map_add
  map_mul' := by
    intro x y
    change (TensorProduct.congr f g) (x*y) =
      (TensorProduct.congr f g) x * (TensorProduct.congr f g) y
    induction x using TensorProduct.induction_on with
    | zero => simp only [zero_mul,map_zero,zero_mul]
    | add x z hx hz => rw [add_mul,map_add,hx,hz,map_add,add_mul]
    | tmul a b =>
        induction y using TensorProduct.induction_on with
        | zero => simp only [mul_zero,map_zero,mul_zero]
        | add y z hy hz => rw [mul_add,map_add,hy,hz,map_add,mul_add]
        | tmul c d =>
            simp only [Algebra.TensorProduct.tmul_mul_tmul,TensorProduct.congr_tmul,hf,hg]

@[simp] theorem tensorSemilinearRingEquiv_tmul
    (f : A ≃ₛₗ[σ] C) (g : B ≃ₛₗ[σ] D)
    (hf : ∀ x y, f (x*y) = f x * f y)
    (hg : ∀ x y, g (x*y) = g x * g y) (x : A) (y : B) :
    tensorSemilinearRingEquiv f g hf hg (x ⊗ₜ[R] y) = f x ⊗ₜ[S] g y := rfl

end VasiuICM
#print axioms VasiuICM.tensorSemilinearRingEquiv
