import RequestProject.Reuse.TruncatedPolynomialFirstOrderEvaluationFactor

/-! Native original-type consumers, initially prepared source-only.
Separate verification receipts record the outcome of focused checks.
All 12 proposed leaf exports are consumed below, followed by exact native
object/hom constructors, bodies, operations, finite specialization and stage
readbacks. Raw ideal subtypes are written explicitly where endpoints matter.
-/
noncomputable section
namespace VasiuICM.TruncatedPolynomialFirstOrderEvaluationFactorConsumer
open TruncatedPolynomialNilAlgebra TruncatedPolynomialNilEvaluation
universe uA uσ uX
variable (A : Type uA) [CommRing A] (σ : Type uσ)
  (X : AugmentationNilAlgebra.{uA,uX} A) (v : σ → X)
attribute [local instance] NilpotentIdealAugmentation.idealScalarTower
  NilpotentIdealAugmentation.idealCommutingScalars

-- Export 1: actual multiplication implies the native augmentation bound.
theorem native_square_zero (hmul : ∀ x y : X, x * y = 0) :
    (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) ^ 2 = ⊥ :=
  augmentation_square_zero_of_mul_zero A X hmul

-- Export 2: the higher exponent is a conclusion, not a hypothesis.
theorem native_bound
    (h2 : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) ^ 2 = ⊥)
    (j : ℕ) :
    (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) ^ ((j + 1) + 1) = ⊥ :=
  firstOrderTargetBound A X h2 j

-- Export 3: the native map has exactly the raw image-ideal source and target.
example (j : ℕ) : (Ideal.map (Ideal.Quotient.mk ((Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ ((j + 1) + 1)))
      (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A)))) →ₙₐ[A]
    (Ideal.map (Ideal.Quotient.mk ((Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ ((1) + 1)))
      (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A)))) := toFirstOrder A σ j

-- Export 4: the zero-stage map is native identity on the actual J_1 subtype.
example : toFirstOrder A σ 0 = NonUnitalAlgHom.id A (Ideal.map (Ideal.Quotient.mk ((Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ ((1) + 1)))
      (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A)))) :=
  toFirstOrder_zero A σ

-- Export 5: successor is literal composition of native nonunital homs.
example (j : ℕ) : toFirstOrder A σ (j + 1) =
    (toFirstOrder A σ j).comp (step A σ (j + 1)) := toFirstOrder_succ A σ j

-- Export 6: the actual subtype constructor, not just the mkIdeal alias.
example (j : ℕ) (p : Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) :
    toFirstOrder A σ j (⟨Ideal.Quotient.mk ((Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ ((j + 1) + 1)) (↑p : MvPolynomial σ A),
        Ideal.mem_map_of_mem _ p.property⟩ : (Ideal.map (Ideal.Quotient.mk ((Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ ((j + 1) + 1)))
      (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))))) =
      (⟨Ideal.Quotient.mk ((Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ ((1) + 1)) (↑p : MvPolynomial σ A),
        Ideal.mem_map_of_mem _ p.property⟩ : (Ideal.map (Ideal.Quotient.mk ((Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ ((1) + 1)))
      (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))))) :=
  toFirstOrder_mkIdeal A σ j p

-- Export 7: actual quotient-variable coordinates on both sides.
example (j : ℕ) (i : σ) :
    (toFirstOrder A σ j (generator A σ (j + 1) i) : (MvPolynomial σ A ⧸ (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ ((1) + 1))) =
      Ideal.Quotient.mk ((Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ (1 + 1)) (MvPolynomial.X i) :=
  congrArg (fun z : (Ideal.map (Ideal.Quotient.mk ((Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ ((1) + 1)))
      (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A)))) => (z : (MvPolynomial σ A ⧸ (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ ((1) + 1))))
    (toFirstOrder_generator A σ j i)

-- Export 8: surjectivity on the literal raw-ideal carrier.
example (j : ℕ) : Function.Surjective
    (toFirstOrder A σ j : (Ideal.map (Ideal.Quotient.mk ((Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ ((j + 1) + 1)))
      (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A)))) → (Ideal.map (Ideal.Quotient.mk ((Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ ((1) + 1)))
      (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))))) :=
  toFirstOrder_surjective A σ j

variable (h2 : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) ^ 2 = ⊥)

-- Export 9: the raw J_(j+1) →ₙₐ[A] X equality retains independent uX.
example (j : ℕ) :
    ((evaluation A σ X v 1 h2).comp (toFirstOrder A σ j) :
      (Ideal.map (Ideal.Quotient.mk ((Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ ((j + 1) + 1)))
      (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A)))) →ₙₐ[A] X) =
      evaluation A σ X v (j + 1) (firstOrderTargetBound A X h2 j) :=
  evaluation_comp_toFirstOrder A σ X v h2 j

-- Export 10: pointwise native quotient-ideal element.
example (j : ℕ) (x : (Ideal.map (Ideal.Quotient.mk ((Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ ((j + 1) + 1)))
      (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))))) :
    evaluation A σ X v (j + 1) (firstOrderTargetBound A X h2 j) x =
      evaluation A σ X v 1 h2 (toFirstOrder A σ j x) :=
  evaluation_firstOrderFactor_apply A σ X v h2 j x

-- Export 11: preserve an existing explicit exponent proof.
example (j : ℕ)
    (hpow : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) ^ ((j + 1) + 1) = ⊥) :
    ((evaluation A σ X v 1 h2).comp (toFirstOrder A σ j) :
      (Ideal.map (Ideal.Quotient.mk ((Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ ((j + 1) + 1)))
      (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A)))) →ₙₐ[A] X) = evaluation A σ X v (j + 1) hpow :=
  evaluation_comp_toFirstOrder_bound A σ X v h2 j hpow

-- Export 12: the strongest endpoint requires only actual multiplication zero.
example (hmul : ∀ x y : X, x * y = 0) (j : ℕ) :
    (evaluation A σ X v (j + 1)
        (firstOrderTargetBound A X (augmentation_square_zero_of_mul_zero A X hmul) j) :
      (Ideal.map (Ideal.Quotient.mk ((Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ ((j + 1) + 1)))
      (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A)))) →ₙₐ[A] X) =
      (evaluation A σ X v 1 (augmentation_square_zero_of_mul_zero A X hmul)).comp
        (toFirstOrder A σ j) :=
  evaluation_firstOrderFactor_mul_zero A σ X v hmul j

-- Exact raw object constructor; this retains native ideal multiplication.
example (j : ℕ) :
    (object A σ (j + 1) : AugmentationNilAlgebra.{uA,max uA uσ} A) =
      NilpotentIdealAugmentation.ofPositivePowEqBot A (MvPolynomial σ A ⧸ (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ ((j + 1) + 1))
        (Ideal.map (Ideal.Quotient.mk ((Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ ((j + 1) + 1)))
      (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A)))) ((j + 1) + 1) (Nat.zero_lt_succ (j + 1))
        (imageIdeal_pow_eq_bot A σ (j + 1)) := rfl

example (j : ℕ) : (object A σ (j + 1)).carrier = ↥(Ideal.map (Ideal.Quotient.mk ((Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ ((j + 1) + 1)))
      (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A)))) := rfl

-- Native subtype operations are the actual polynomial-quotient operations.
example (j : ℕ) (x y : (Ideal.map (Ideal.Quotient.mk ((Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ ((j + 1) + 1)))
      (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))))) :
    ((x * y : (Ideal.map (Ideal.Quotient.mk ((Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ ((j + 1) + 1)))
      (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))))) : (MvPolynomial σ A ⧸ (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ ((j + 1) + 1))) =
      (x : (MvPolynomial σ A ⧸ (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ ((j + 1) + 1))) * (y : (MvPolynomial σ A ⧸ (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ ((j + 1) + 1))) := rfl

-- Native NonUnitalAlgHom constructor and all preserved operations.
example (j : ℕ) : toFirstOrder A σ (j + 1) =
    { toFun := fun x => toFirstOrder A σ j (step A σ (j + 1) x)
      map_zero' :=
        (congrArg (toFirstOrder A σ j) (NonUnitalAlgHom.map_zero (step A σ (j + 1)))).trans
          (NonUnitalAlgHom.map_zero (toFirstOrder A σ j))
      map_add' := fun x y =>
        (congrArg (toFirstOrder A σ j) (NonUnitalAlgHom.map_add (step A σ (j + 1)) x y)).trans
          (NonUnitalAlgHom.map_add (toFirstOrder A σ j)
            (step A σ (j + 1) x) (step A σ (j + 1) y))
      map_mul' := fun x y =>
        (congrArg (toFirstOrder A σ j) (NonUnitalAlgHom.map_mul (step A σ (j + 1)) x y)).trans
          (NonUnitalAlgHom.map_mul (toFirstOrder A σ j)
            (step A σ (j + 1) x) (step A σ (j + 1) y))
      map_smul' := fun a x =>
        (congrArg (toFirstOrder A σ j) (NonUnitalAlgHom.map_smul (step A σ (j + 1)) a x)).trans
          (NonUnitalAlgHom.map_smul (toFirstOrder A σ j) a (step A σ (j + 1) x)) } := by
  apply DFunLike.ext
  intro x
  rfl

example (j : ℕ) (x : (Ideal.map (Ideal.Quotient.mk ((Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ (((j + 1) + 1) + 1)))
      (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))))) :
    toFirstOrder A σ (j + 1) x =
      toFirstOrder A σ j (step A σ (j + 1) x) := rfl
example (j : ℕ) : toFirstOrder A σ j 0 = 0 := NonUnitalAlgHom.map_zero (toFirstOrder A σ j)
example (j : ℕ) (x y : (Ideal.map (Ideal.Quotient.mk ((Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ ((j + 1) + 1)))
      (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))))) :
    toFirstOrder A σ j (x + y) = toFirstOrder A σ j x + toFirstOrder A σ j y :=
  NonUnitalAlgHom.map_add (toFirstOrder A σ j) x y
example (j : ℕ) (x y : (Ideal.map (Ideal.Quotient.mk ((Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ ((j + 1) + 1)))
      (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))))) :
    toFirstOrder A σ j (x * y) = toFirstOrder A σ j x * toFirstOrder A σ j y :=
  NonUnitalAlgHom.map_mul (toFirstOrder A σ j) x y
example (j : ℕ) (a : A) (x : (Ideal.map (Ideal.Quotient.mk ((Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ ((j + 1) + 1)))
      (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))))) :
    toFirstOrder A σ j (a • x) = a • toFirstOrder A σ j x :=
  NonUnitalAlgHom.map_smul (toFirstOrder A σ j) a x

-- Literal evaluation body at both degrees, after the proved factorization.
example (j : ℕ) (x : (Ideal.map (Ideal.Quotient.mk ((Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ ((j + 1) + 1)))
      (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))))) :
    (ambientEval A σ X v (j + 1) (firstOrderTargetBound A X h2 j)
        (x : (MvPolynomial σ A ⧸ (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ ((j + 1) + 1)))).snd =
      (ambientEval A σ X v 1 h2
        (toFirstOrder A σ j x : (MvPolynomial σ A ⧸ (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ ((1) + 1)))).snd :=
  evaluation_firstOrderFactor_apply A σ X v h2 j x

example (j : ℕ) (x : (Ideal.map (Ideal.Quotient.mk ((Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ ((j + 1) + 1)))
      (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))))) :
    evaluation A σ X v (j + 1) (firstOrderTargetBound A X h2 j) x =
      (ambientEval A σ X v (j + 1) (firstOrderTargetBound A X h2 j)
        (x : (MvPolynomial σ A ⧸ (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ ((j + 1) + 1)))).snd := rfl
example (j : ℕ) (x y : (Ideal.map (Ideal.Quotient.mk ((Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ ((j + 1) + 1)))
      (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))))) :
    evaluation A σ X v (j + 1) (firstOrderTargetBound A X h2 j) (x * y) =
      evaluation A σ X v (j + 1) (firstOrderTargetBound A X h2 j) x *
        evaluation A σ X v (j + 1) (firstOrderTargetBound A X h2 j) y :=
  NonUnitalAlgHom.map_mul (evaluation A σ X v (j + 1) (firstOrderTargetBound A X h2 j)) x y

-- Concrete indexing readbacks: J_1 identity, J_2→J_1, J_3→J_2→J_1.
example : toFirstOrder A σ 0 = NonUnitalAlgHom.id A (imageIdeal A σ 1) := rfl
example : toFirstOrder A σ 1 = step A σ 1 := by
  apply DFunLike.ext
  intro x
  rfl
example : toFirstOrder A σ 2 = (step A σ 1).comp (step A σ 2) := by
  apply DFunLike.ext
  intro x
  rfl

-- Fin r uses uσ = 0 in this RAW ALGEBRA theorem only. No G specialization.
example (r : ℕ) (Y : AugmentationNilAlgebra.{uA,uA} A) (w : Fin r → Y)
    (hmul : ∀ x y : Y, x * y = 0) (j : ℕ) :
    evaluation A (Fin r) Y w (j + 1)
        (firstOrderTargetBound A Y (augmentation_square_zero_of_mul_zero A Y hmul) j) =
      (evaluation A (Fin r) Y w 1 (augmentation_square_zero_of_mul_zero A Y hmul)).comp
        (toFirstOrder A (Fin r) j) :=
  evaluation_firstOrderFactor_mul_zero A (Fin r) Y w hmul j

example (j : ℕ) : Type (max uA uσ) := (MvPolynomial σ A ⧸ (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))) ^ ((j + 1) + 1))
example : Type (max uA uX) := Unitization A X

end VasiuICM.TruncatedPolynomialFirstOrderEvaluationFactorConsumer

set_option pp.universes true
set_option pp.explicit false
set_option pp.maxSteps 100000
set_option pp.proofs true
set_option pp.fullNames true
#check @VasiuICM.TruncatedPolynomialNilEvaluation.augmentation_square_zero_of_mul_zero
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.augmentation_square_zero_of_mul_zero
#check @VasiuICM.TruncatedPolynomialNilEvaluation.firstOrderTargetBound
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.firstOrderTargetBound
#check @VasiuICM.TruncatedPolynomialNilEvaluation.toFirstOrder
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.toFirstOrder
#check @VasiuICM.TruncatedPolynomialNilEvaluation.toFirstOrder_zero
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.toFirstOrder_zero
#check @VasiuICM.TruncatedPolynomialNilEvaluation.toFirstOrder_succ
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.toFirstOrder_succ
#check @VasiuICM.TruncatedPolynomialNilEvaluation.toFirstOrder_mkIdeal
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.toFirstOrder_mkIdeal
#check @VasiuICM.TruncatedPolynomialNilEvaluation.toFirstOrder_generator
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.toFirstOrder_generator
#check @VasiuICM.TruncatedPolynomialNilEvaluation.toFirstOrder_surjective
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.toFirstOrder_surjective
#check @VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_comp_toFirstOrder
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_comp_toFirstOrder
#check @VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_firstOrderFactor_apply
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_firstOrderFactor_apply
#check @VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_comp_toFirstOrder_bound
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_comp_toFirstOrder_bound
#check @VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_firstOrderFactor_mul_zero
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_firstOrderFactor_mul_zero
#print axioms VasiuICM.TruncatedPolynomialFirstOrderEvaluationFactorConsumer.native_square_zero
#print axioms VasiuICM.TruncatedPolynomialFirstOrderEvaluationFactorConsumer.native_bound
