import RequestProject.Reuse.TruncatedPolynomialNilEvaluationDegreeCoherence

/-! M1907 compiler-free native degree-coherence endpoint and readback consumers. -/
noncomputable section
namespace VasiuICM.TruncatedPolynomialNilEvaluation.DegreeConsumer
open TruncatedPolynomialNilAlgebra
universe uA uσ uX
variable (A : Type uA) [CommRing A] (σ : Type uσ)
  (X : AugmentationNilAlgebra.{uA,uX} A) (v : σ → X) (n : ℕ)
  (hX : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) ^ (n + 1) = ⊥)
  (hnext : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) ^ ((n + 1) + 1) = ⊥)

example : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) ^ ((n + 1) + 1) = ⊥ :=
  nextBound A X n hX
example (hX' : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) ^ (n + 1) = ⊥) :
    evaluation A σ X v n hX = evaluation A σ X v n hX' :=
  evaluation_bound_irrel A σ X v n hX hX'
example (q : quotient A σ (n + 1)) :
    ambientEval A σ X v n hX (ambientStep A σ n q) =
      ambientEval A σ X v (n + 1) hnext q :=
  ambientEval_step_apply A σ X v n hX hnext q
example : (ambientEval A σ X v n hX).comp (ambientStep A σ n) =
    ambientEval A σ X v (n + 1) hnext := ambientEval_step A σ X v n hX hnext
example (x : object A σ (n + 1)) :
    evaluation A σ X v n hX (step A σ n x) =
      evaluation A σ X v (n + 1) hnext x :=
  evaluation_step_apply A σ X v n hX hnext x
example : (evaluation A σ X v n hX).comp (step A σ n) =
    evaluation A σ X v (n + 1) hnext := evaluation_step A σ X v n hX hnext
example : (evaluation A σ X v n hX).comp (step A σ n) =
    evaluation A σ X v (n + 1) (nextBound A X n hX) :=
  evaluation_step_nextBound A σ X v n hX

-- Literal source step and original source and target operations are retained.
example (x : object A σ (n + 1)) :
    (step A σ n x : quotient A σ n) = ambientStep A σ n (x : quotient A σ (n + 1)) := rfl
example (p : variableIdeal A σ) : step A σ n (mkIdeal A σ (n + 1) p) =
    mkIdeal A σ n p := rfl
-- Literal evaluation body and genuine native structure fields.
example (x : object A σ n) : evaluation A σ X v n hX x =
    (ambientEval A σ X v n hX (x : quotient A σ n)).snd := rfl
example : evaluation A σ X v n hX 0 = 0 := map_zero _
example (x y : object A σ n) : evaluation A σ X v n hX (x + y) =
    evaluation A σ X v n hX x + evaluation A σ X v n hX y := map_add _ _ _
example (x y : object A σ n) : evaluation A σ X v n hX (x * y) =
    evaluation A σ X v n hX x * evaluation A σ X v n hX y := map_mul _ _ _
example (a : A) (x : object A σ n) : evaluation A σ X v n hX (a • x) =
    a • evaluation A σ X v n hX x := map_smul _ _ _
example : step A σ n 0 = 0 := map_zero _
example (x y : object A σ (n + 1)) : step A σ n (x + y) =
    step A σ n x + step A σ n y := (step A σ n).map_add' x y
example (x y : object A σ (n + 1)) : step A σ n (x * y) =
    step A σ n x * step A σ n y := map_mul _ _ _
example (a : A) (x : object A σ (n + 1)) : step A σ n (a • x) =
    a • step A σ n x := (step A σ n).map_smul' a x
example : Type (max uA uσ) := quotient A σ n
example : Type (max uA uX) := Unitization A X
end VasiuICM.TruncatedPolynomialNilEvaluation.DegreeConsumer

set_option pp.universes true
set_option pp.explicit true
#check @VasiuICM.TruncatedPolynomialNilEvaluation.nextBound
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.nextBound
#check @VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_bound_irrel
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_bound_irrel
#check @VasiuICM.TruncatedPolynomialNilEvaluation.ambientEval_step_apply
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.ambientEval_step_apply
#check @VasiuICM.TruncatedPolynomialNilEvaluation.ambientEval_step
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.ambientEval_step
#check @VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_step_apply
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_step_apply
#check @VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_step
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_step
#check @VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_step_nextBound
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_step_nextBound
