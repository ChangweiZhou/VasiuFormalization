import RequestProject.Reuse.TruncatedPolynomialNilAlgebra
/-! Native constructor/context consumers. -/
noncomputable section
namespace VasiuICM.TruncatedPolynomialNilAlgebra.Consumer
open CategoryTheory
universe uA uσ
variable (A : Type uA) [CommRing A] (σ : Type uσ)
attribute [local instance] NilpotentIdealAugmentation.idealScalarTower
  NilpotentIdealAugmentation.idealCommutingScalars

example : polynomial A σ = MvPolynomial σ A := rfl
example : variableIdeal A σ = Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A)) := rfl
example (n : ℕ) : quotient A σ n =
    (MvPolynomial σ A ⧸ (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ (n + 1)) := rfl
example (n : ℕ) : imageIdeal A σ n =
    Ideal.map (Ideal.Quotient.mk ((Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ (n + 1)))
      (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) := rfl
example (n : ℕ) : Algebra A (quotient A σ n) := inferInstance
example (n : ℕ) : NonUnitalCommRing (imageIdeal A σ n) := inferInstance
example (n : ℕ) : Module A (imageIdeal A σ n) := inferInstance
example (n : ℕ) : IsScalarTower A (imageIdeal A σ n) (imageIdeal A σ n) := inferInstance
example (n : ℕ) : SMulCommClass A (imageIdeal A σ n) (imageIdeal A σ n) := inferInstance
example (n : ℕ) : (imageIdeal A σ n) ^ (n + 1) = ⊥ := imageIdeal_pow_eq_bot A σ n
example (n : ℕ) : AugmentationNilAlgebra.{uA,max uA uσ} A := object A σ n
example (r n : ℕ) : AugmentationNilAlgebra.{uA,uA} A := finiteObject A r n
example (r n : ℕ) : finiteObject A r n = object A (Fin r) n := rfl
example (n : ℕ) : object A σ n =
    NilpotentIdealAugmentation.ofPositivePowEqBot A (quotient A σ n) (imageIdeal A σ n)
      (n + 1) (Nat.zero_lt_succ n) (imageIdeal_pow_eq_bot A σ n) := rfl
example (n : ℕ) : (object A σ n).carrier = imageIdeal A σ n := rfl
example (n : ℕ) : (object A σ n).ringStructure =
    (inferInstance : NonUnitalCommRing (imageIdeal A σ n)) := rfl
example (n : ℕ) : (object A σ n).moduleStructure =
    (inferInstance : Module A (imageIdeal A σ n)) := rfl
example (n : ℕ) : (object A σ n).scalarTower =
    NilpotentIdealAugmentation.idealScalarTower A (quotient A σ n) (imageIdeal A σ n) := rfl
example (n : ℕ) : (object A σ n).commutingScalars =
    NilpotentIdealAugmentation.idealCommutingScalars A (quotient A σ n) (imageIdeal A σ n) := rfl
example (n : ℕ) : (object A σ n).nilpotent =
    ⟨n + 1, NilpotentIdealAugmentation.augmentation_pow_eq_bot A
      (quotient A σ n) (imageIdeal A σ n) (n + 1) (Nat.zero_lt_succ n)
      (imageIdeal_pow_eq_bot A σ n)⟩ := rfl
example (n : ℕ) (x y : object A σ n) :
    ((x * y : object A σ n) : quotient A σ n) = (x : quotient A σ n) * (y : quotient A σ n) := rfl
example (n : ℕ) (a : A) (x : object A σ n) :
    ((a • x : object A σ n) : quotient A σ n) = a • (x : quotient A σ n) := rfl
example (n : ℕ) (p : variableIdeal A σ) :
    ((mkIdeal A σ n p) : quotient A σ n) =
      Ideal.Quotient.mk ((variableIdeal A σ) ^ (n + 1)) (p : polynomial A σ) := rfl
example (n : ℕ) : Function.Surjective (mkIdeal A σ n) := mkIdeal_surjective A σ n
example (n : ℕ) : quotient A σ (n + 1) →ₐ[A] quotient A σ n := ambientStep A σ n
example (n : ℕ) : (ambientStep A σ n).toRingHom =
    idealPowerQuotientStep (polynomial A σ) (variableIdeal A σ) (n + 1) := ambientStep_toRingHom A σ n
example (n : ℕ) (x : imageIdeal A σ (n + 1)) :
    ambientStep A σ n (x : quotient A σ (n + 1)) ∈ imageIdeal A σ n :=
  ambientStep_mem_imageIdeal A σ n x
example (n : ℕ) : object A σ (n + 1) →ₙₐ[A] object A σ n := step A σ n
example (n : ℕ) : object A σ (n + 1) ⟶ object A σ n := step A σ n
example (n : ℕ) (x : object A σ (n + 1)) :
    ((step A σ n x) : quotient A σ n) = ambientStep A σ n (x : quotient A σ (n + 1)) := rfl
example (n : ℕ) (p : variableIdeal A σ) :
    step A σ n (mkIdeal A σ (n + 1) p) = mkIdeal A σ n p := step_mkIdeal A σ n p
example (n : ℕ) : Function.Surjective (step A σ n) := step_surjective A σ n
example (n : ℕ) (x y : object A σ (n + 1))
    (hx : step A σ n x = 0) (hy : step A σ n y = 0) : x * y = 0 :=
  step_kernel_mul_zero A σ n x y hx hy
end VasiuICM.TruncatedPolynomialNilAlgebra.Consumer
