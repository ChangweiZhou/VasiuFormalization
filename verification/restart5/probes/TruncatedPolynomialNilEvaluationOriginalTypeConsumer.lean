import RequestProject.Reuse.TruncatedPolynomialNilEvaluation
/-! Native constructor, field, operation, context, and full endpoint consumers.
M1905 compiler-free draft; this file is not claimed checked. -/
noncomputable section
namespace VasiuICM.TruncatedPolynomialNilEvaluation.Consumer
open TruncatedPolynomialNilAlgebra
universe uA uσ uX
variable (A : Type uA) [CommRing A] (σ : Type uσ)
  (X : AugmentationNilAlgebra.{uA,uX} A) (v : σ → X)
attribute [local instance] NilpotentIdealAugmentation.idealScalarTower
  NilpotentIdealAugmentation.idealCommutingScalars

example : polynomial A σ →ₐ[A] Unitization A X := polynomialEval A σ X v
example : polynomialEval A σ X v = MvPolynomial.aeval (fun i => (v i : Unitization A X)) := rfl
example (i : σ) : polynomialEval A σ X v (MvPolynomial.X i) = (v i : Unitization A X) :=
  polynomialEval_X A σ X v i
example : variableIdeal A σ ≤ Ideal.comap (polynomialEval A σ X v).toRingHom
    (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) := variableIdeal_le_comap A σ X v
example : Ideal.map (polynomialEval A σ X v).toRingHom (variableIdeal A σ) ≤
    RingHom.ker (VasiuNilpotentSplitTest.augmentation A X) := map_variableIdeal_le A σ X v

variable (n : ℕ)
  (hpow : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) ^ (n + 1) = ⊥)

example : Ideal.map (polynomialEval A σ X v).toRingHom ((variableIdeal A σ) ^ (n + 1)) = ⊥ :=
  map_variableIdeal_pow_eq_bot A σ X v n hpow
example (p : polynomial A σ) (hp : p ∈ (variableIdeal A σ) ^ (n + 1)) :
    polynomialEval A σ X v p = 0 := polynomialEval_power_zero A σ X v n hpow p hp
example : quotient A σ n →ₐ[A] Unitization A X := ambientEval A σ X v n hpow
example : ambientEval A σ X v n hpow =
    Ideal.Quotient.liftₐ ((variableIdeal A σ) ^ (n + 1)) (polynomialEval A σ X v)
      (polynomialEval_power_zero A σ X v n hpow) := rfl
example (p : polynomial A σ) : ambientEval A σ X v n hpow
    (Ideal.Quotient.mk ((variableIdeal A σ) ^ (n + 1)) p) = polynomialEval A σ X v p :=
  ambientEval_mk A σ X v n hpow p
example (x : imageIdeal A σ n) : ambientEval A σ X v n hpow (x : quotient A σ n) ∈
    RingHom.ker (VasiuNilpotentSplitTest.augmentation A X) :=
  ambientEval_mem_augmentation A σ X v n hpow x
example (x : imageIdeal A σ n) : (ambientEval A σ X v n hpow (x : quotient A σ n)).fst = 0 :=
  ambientEval_fst_zero A σ X v n hpow x
example : object A σ n →ₙₐ[A] RingHom.ker (VasiuNilpotentSplitTest.augmentation A X) :=
  augmentationEval A σ X v n hpow
example (x : object A σ n) :
    (augmentationEval A σ X v n hpow x : Unitization A X) =
      ambientEval A σ X v n hpow (x : quotient A σ n) := rfl
example (x : object A σ n) : (augmentationEval A σ X v n hpow x).property =
    ambientEval_mem_augmentation A σ X v n hpow x := rfl
example (x y : imageIdeal A σ n) :
    (ambientEval A σ X v n hpow ((x : quotient A σ n) * (y : quotient A σ n))).snd =
      (ambientEval A σ X v n hpow (x : quotient A σ n)).snd *
      (ambientEval A σ X v n hpow (y : quotient A σ n)).snd :=
  ambientEval_snd_mul A σ X v n hpow x y
example : object A σ n →ₙₐ[A] X := evaluation A σ X v n hpow
example (x : object A σ n) : evaluation A σ X v n hpow x =
    (ambientEval A σ X v n hpow (x : quotient A σ n)).snd := evaluation_apply A σ X v n hpow x
example (x : object A σ n) : evaluation A σ X v n hpow x =
    (Unitization.sndHom A X) (augmentationEval A σ X v n hpow x : Unitization A X) := rfl
example (p : variableIdeal A σ) : evaluation A σ X v n hpow (mkIdeal A σ n p) =
    (polynomialEval A σ X v (p : polynomial A σ)).snd := evaluation_mkIdeal A σ X v n hpow p
example (i : σ) : generator A σ n i =
    mkIdeal A σ n ⟨MvPolynomial.X i, Ideal.subset_span ⟨i, rfl⟩⟩ := rfl
example (i : σ) : ambientEval A σ X v n hpow (generator A σ n i : quotient A σ n) =
    (v i : Unitization A X) := ambientEval_generator A σ X v n hpow i
example (i : σ) : evaluation A σ X v n hpow (generator A σ n i) = v i :=
  evaluation_generator A σ X v n hpow i

-- Literal native NonUnitalAlgHom constructor readback.
example : evaluation A σ X v n hpow =
    ({ toFun := fun x => (ambientEval A σ X v n hpow (x : quotient A σ n)).snd
       map_zero' := by
         change (Unitization.sndHom A X) (ambientEval A σ X v n hpow 0) = 0
         rw [map_zero, map_zero]
       map_add' := by
         intro x y
         change (Unitization.sndHom A X) (ambientEval A σ X v n hpow
           ((x : quotient A σ n) + (y : quotient A σ n))) = _
         simp only [map_add]
         rfl
       map_mul' := ambientEval_snd_mul A σ X v n hpow
       map_smul' := by
         intro a x
         change (Unitization.sndHom A X) (ambientEval A σ X v n hpow
           (a • (x : quotient A σ n))) = _
         simp only [map_smul]
         rfl } : object A σ n →ₙₐ[A] X) := rfl
example : augmentationEval A σ X v n hpow =
    ({ toFun := fun x => ⟨ambientEval A σ X v n hpow x,
         ambientEval_mem_augmentation A σ X v n hpow x⟩
       map_zero' := Subtype.ext (map_zero (ambientEval A σ X v n hpow))
       map_add' := fun x y => Subtype.ext (map_add (ambientEval A σ X v n hpow)
         (x : quotient A σ n) (y : quotient A σ n))
       map_mul' := fun x y => Subtype.ext (map_mul (ambientEval A σ X v n hpow)
         (x : quotient A σ n) (y : quotient A σ n))
       map_smul' := fun a x => Subtype.ext (map_smul (ambientEval A σ X v n hpow)
         a (x : quotient A σ n)) } : object A σ n →ₙₐ[A]
           RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) := rfl

-- Native AlgHom laws and actual nonunital target operations.
example : ambientEval A σ X v n hpow 0 = 0 := (ambientEval A σ X v n hpow).map_zero
example : ambientEval A σ X v n hpow 1 = 1 := (ambientEval A σ X v n hpow).map_one
example (a : A) : ambientEval A σ X v n hpow (algebraMap A (quotient A σ n) a) =
    algebraMap A (Unitization A X) a := (ambientEval A σ X v n hpow).commutes a
example (x y : quotient A σ n) : ambientEval A σ X v n hpow (x + y) =
    ambientEval A σ X v n hpow x + ambientEval A σ X v n hpow y := map_add _ _ _
example (x y : quotient A σ n) : ambientEval A σ X v n hpow (x * y) =
    ambientEval A σ X v n hpow x * ambientEval A σ X v n hpow y := map_mul _ _ _
example (a : A) (x : quotient A σ n) : ambientEval A σ X v n hpow (a • x) =
    a • ambientEval A σ X v n hpow x := map_smul _ _ _
example : evaluation A σ X v n hpow 0 = 0 := (evaluation A σ X v n hpow).map_zero
example (x y : object A σ n) : evaluation A σ X v n hpow (x + y) =
    evaluation A σ X v n hpow x + evaluation A σ X v n hpow y := map_add _ _ _
example (x y : object A σ n) : evaluation A σ X v n hpow (x * y) =
    evaluation A σ X v n hpow x * evaluation A σ X v n hpow y := map_mul _ _ _
example (a : A) (x : object A σ n) : evaluation A σ X v n hpow (a • x) =
    a • evaluation A σ X v n hpow x := map_smul _ _ _

-- The ambient source and target universes are allowed to differ.
example : Type (max uA uσ) := quotient A σ n
example : Type (max uA uX) := Unitization A X
example (r : ℕ) (w : Fin r → X) : finiteObject A r n →ₙₐ[A] X :=
  evaluation A (Fin r) X w n hpow
end VasiuICM.TruncatedPolynomialNilEvaluation.Consumer
