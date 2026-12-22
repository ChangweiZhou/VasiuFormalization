import RequestProject.Reuse.TruncatedPolynomialNilAlgebra
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! M1905 compiler-free draft: bounded evaluation into genuine nil algebras.
No coordinate bijection, universality, naturality, or representation is asserted.
The supplied exponent is retained; no nilpotence witness is chosen. -/
noncomputable section
namespace VasiuICM.TruncatedPolynomialNilEvaluation
open TruncatedPolynomialNilAlgebra
universe uA uσ uX
variable (A : Type uA) [CommRing A] (σ : Type uσ)
  (X : AugmentationNilAlgebra.{uA,uX} A) (v : σ → X)

attribute [local instance] NilpotentIdealAugmentation.idealScalarTower
  NilpotentIdealAugmentation.idealCommutingScalars

/-- Evaluation uses the actual Unitization ring, including the X*X term. -/
def polynomialEval : polynomial A σ →ₐ[A] Unitization A X :=
  MvPolynomial.aeval (fun i => (v i : Unitization A X))

@[simp] theorem polynomialEval_X (i : σ) :
    polynomialEval A σ X v (MvPolynomial.X i) = (v i : Unitization A X) :=
  MvPolynomial.aeval_X _ i

/-- The variables generate an ideal mapping into the actual augmentation kernel. -/
theorem variableIdeal_le_comap :
    variableIdeal A σ ≤ Ideal.comap (polynomialEval A σ X v).toRingHom
      (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change (polynomialEval A σ X v (MvPolynomial.X i)).fst = 0
  rw [polynomialEval_X]
  rfl

theorem map_variableIdeal_le :
    Ideal.map (polynomialEval A σ X v).toRingHom (variableIdeal A σ) ≤
      RingHom.ker (VasiuNilpotentSplitTest.augmentation A X) :=
  Ideal.map_le_iff_le_comap.mpr (variableIdeal_le_comap A σ X v)

variable (n : ℕ)
  (hpow : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) ^ (n + 1) = ⊥)

include hpow in
/-- The explicit target bound annihilates exactly the defining source power. -/
theorem map_variableIdeal_pow_eq_bot :
    Ideal.map (polynomialEval A σ X v).toRingHom ((variableIdeal A σ) ^ (n + 1)) = ⊥ := by
  apply le_antisymm _ bot_le
  rw [Ideal.map_pow]
  exact (pow_le_pow_left' (map_variableIdeal_le A σ X v) (n + 1)).trans (le_of_eq hpow)

include hpow in
theorem polynomialEval_power_zero (p : polynomial A σ)
    (hp : p ∈ (variableIdeal A σ) ^ (n + 1)) : polynomialEval A σ X v p = 0 := by
  have h := Ideal.mem_map_of_mem (polynomialEval A σ X v).toRingHom hp
  rw [map_variableIdeal_pow_eq_bot A σ X v n hpow] at h
  exact (Submodule.mem_bot _).mp h

/-- Actual A-algebra descent to the truncated ambient polynomial ring. -/
def ambientEval : quotient A σ n →ₐ[A] Unitization A X :=
  Ideal.Quotient.liftₐ ((variableIdeal A σ) ^ (n + 1)) (polynomialEval A σ X v)
    (polynomialEval_power_zero A σ X v n hpow)

@[simp] theorem ambientEval_mk (p : polynomial A σ) :
    ambientEval A σ X v n hpow
      (Ideal.Quotient.mk ((variableIdeal A σ) ^ (n + 1)) p) = polynomialEval A σ X v p := rfl

/-- Restriction to the image ideal is proved using actual ideal representatives. -/
theorem ambientEval_mem_augmentation (x : imageIdeal A σ n) :
    ambientEval A σ X v n hpow (x : quotient A σ n) ∈
      RingHom.ker (VasiuNilpotentSplitTest.augmentation A X) := by
  obtain ⟨p, rfl⟩ := mkIdeal_surjective A σ n x
  change polynomialEval A σ X v (p : polynomial A σ) ∈ _
  exact variableIdeal_le_comap A σ X v p.property

theorem ambientEval_fst_zero (x : imageIdeal A σ n) :
    (ambientEval A σ X v n hpow (x : quotient A σ n)).fst = 0 :=
  ambientEval_mem_augmentation A σ X v n hpow x

/-- Bundled restriction, with both source and target native ideal operations. -/
def augmentationEval : object A σ n →ₙₐ[A]
    RingHom.ker (VasiuNilpotentSplitTest.augmentation A X) where
  toFun x := ⟨ambientEval A σ X v n hpow x, ambientEval_mem_augmentation A σ X v n hpow x⟩
  map_zero' := Subtype.ext (map_zero (ambientEval A σ X v n hpow))
  map_add' x y := Subtype.ext (map_add (ambientEval A σ X v n hpow)
    (x : quotient A σ n) (y : quotient A σ n))
  map_mul' x y := Subtype.ext (map_mul (ambientEval A σ X v n hpow)
    (x : quotient A σ n) (y : quotient A σ n))
  map_smul' a x := Subtype.ext (map_smul (ambientEval A σ X v n hpow)
    a (x : quotient A σ n))

/-- snd is multiplicative here only because BOTH base coordinates vanish.
The surviving term is the genuine target multiplication. -/
theorem ambientEval_snd_mul (x y : imageIdeal A σ n) :
    (ambientEval A σ X v n hpow ((x : quotient A σ n) * (y : quotient A σ n))).snd =
      (ambientEval A σ X v n hpow (x : quotient A σ n)).snd *
      (ambientEval A σ X v n hpow (y : quotient A σ n)).snd := by
  rw [map_mul, Unitization.snd_mul, ambientEval_fst_zero A σ X v n hpow x,
    ambientEval_fst_zero A σ X v n hpow y, zero_smul, zero_smul, zero_add, zero_add]

/-- Actual nonunital A-algebra evaluation, not a square-zero replacement. -/
def evaluation : object A σ n →ₙₐ[A] X where
  toFun x := (ambientEval A σ X v n hpow (x : quotient A σ n)).snd
  map_zero' := by
    change (Unitization.sndHom A A X) (ambientEval A σ X v n hpow 0) = 0
    rw [map_zero, map_zero]
  map_add' x y := by
    change (Unitization.sndHom A A X) (ambientEval A σ X v n hpow
      ((x : quotient A σ n) + (y : quotient A σ n))) = _
    simp only [map_add]
    rfl

  map_mul' x y := ambientEval_snd_mul A σ X v n hpow x y
  map_smul' a x := by
    change (Unitization.sndHom A A X) (ambientEval A σ X v n hpow (a • (x : quotient A σ n))) = _
    simp only [map_smul]
    rfl


theorem evaluation_apply (x : object A σ n) :
    evaluation A σ X v n hpow x = (ambientEval A σ X v n hpow (x : quotient A σ n)).snd := rfl

theorem evaluation_mkIdeal (p : variableIdeal A σ) :
    evaluation A σ X v n hpow (mkIdeal A σ n p) =
      (polynomialEval A σ X v (p : polynomial A σ)).snd := rfl

/-- The concrete generator in the actual source image ideal. -/
def generator (i : σ) : object A σ n :=
  mkIdeal A σ n ⟨MvPolynomial.X i, Ideal.subset_span ⟨i, rfl⟩⟩

@[simp] theorem ambientEval_generator (i : σ) :
    ambientEval A σ X v n hpow (generator A σ n i : quotient A σ n) =
      (v i : Unitization A X) := by
  change polynomialEval A σ X v (MvPolynomial.X i) = _
  exact polynomialEval_X A σ X v i

@[simp] theorem evaluation_generator (i : σ) :
    evaluation A σ X v n hpow (generator A σ n i) = v i := by
  exact congrArg (fun x : Unitization _ _ => x.snd) (ambientEval_generator A σ X v n hpow i)

end VasiuICM.TruncatedPolynomialNilEvaluation

set_option pp.universes true
set_option pp.explicit true
#check @VasiuICM.TruncatedPolynomialNilEvaluation.polynomialEval
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.polynomialEval
#check @VasiuICM.TruncatedPolynomialNilEvaluation.polynomialEval_X
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.polynomialEval_X
#check @VasiuICM.TruncatedPolynomialNilEvaluation.variableIdeal_le_comap
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.variableIdeal_le_comap
#check @VasiuICM.TruncatedPolynomialNilEvaluation.map_variableIdeal_le
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.map_variableIdeal_le
#check @VasiuICM.TruncatedPolynomialNilEvaluation.map_variableIdeal_pow_eq_bot
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.map_variableIdeal_pow_eq_bot
#check @VasiuICM.TruncatedPolynomialNilEvaluation.polynomialEval_power_zero
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.polynomialEval_power_zero
#check @VasiuICM.TruncatedPolynomialNilEvaluation.ambientEval
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.ambientEval
#check @VasiuICM.TruncatedPolynomialNilEvaluation.ambientEval_mk
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.ambientEval_mk
#check @VasiuICM.TruncatedPolynomialNilEvaluation.ambientEval_mem_augmentation
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.ambientEval_mem_augmentation
#check @VasiuICM.TruncatedPolynomialNilEvaluation.ambientEval_fst_zero
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.ambientEval_fst_zero
#check @VasiuICM.TruncatedPolynomialNilEvaluation.augmentationEval
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.augmentationEval
#check @VasiuICM.TruncatedPolynomialNilEvaluation.ambientEval_snd_mul
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.ambientEval_snd_mul
#check @VasiuICM.TruncatedPolynomialNilEvaluation.evaluation
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.evaluation
#check @VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_apply
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_apply
#check @VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_mkIdeal
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_mkIdeal
#check @VasiuICM.TruncatedPolynomialNilEvaluation.generator
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.generator
#check @VasiuICM.TruncatedPolynomialNilEvaluation.ambientEval_generator
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.ambientEval_generator
#check @VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_generator
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_generator
