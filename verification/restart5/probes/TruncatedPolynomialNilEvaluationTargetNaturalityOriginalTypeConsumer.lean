import RequestProject.Reuse.TruncatedPolynomialNilEvaluationTargetNaturality

/-! M1907 compiler-free native full endpoint and literal-body consumers. -/
noncomputable section
namespace VasiuICM.TruncatedPolynomialNilEvaluation.TargetConsumer
open TruncatedPolynomialNilAlgebra
universe uA uσ uX uY
variable (A : Type uA) [CommRing A] (σ : Type uσ)
  (X : AugmentationNilAlgebra.{uA,uX} A)
  (Y : AugmentationNilAlgebra.{uA,uY} A)
  (φ : X →ₙₐ[A] Y) (v : σ → X) (n : ℕ)
  (hX : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) ^ (n + 1) = ⊥)
  (hY : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y)) ^ (n + 1) = ⊥)

example : Unitization A X →ₐ[A] Unitization A Y := unitizationMap A X Y φ
example : unitizationMap A X Y φ =
    Unitization.lift ((Unitization.inrNonUnitalAlgHom A Y).comp φ) := rfl
example (z : Unitization A X) : unitizationMap A X Y φ z =
    algebraMap A (Unitization A Y) z.fst + (φ z.snd : Unitization A Y) :=
  unitizationMap_apply A X Y φ z
example (x : X) : unitizationMap A X Y φ (x : Unitization A X) =
    (φ x : Unitization A Y) := unitizationMap_inr A X Y φ x
example (z : Unitization A X) : (unitizationMap A X Y φ z).snd = φ z.snd :=
  unitizationMap_snd A X Y φ z
example : (unitizationMap A X Y φ).comp (polynomialEval A σ X v) =
    polynomialEval A σ Y (fun i => φ (v i)) := polynomialEval_natural A σ X Y φ v
example (q : quotient A σ n) : unitizationMap A X Y φ (ambientEval A σ X v n hX q) =
    ambientEval A σ Y (fun i => φ (v i)) n hY q :=
  ambientEval_natural_apply A σ X Y φ v n hX hY q
example : (unitizationMap A X Y φ).comp (ambientEval A σ X v n hX) =
    ambientEval A σ Y (fun i => φ (v i)) n hY := ambientEval_natural A σ X Y φ v n hX hY
example (x : object A σ n) : φ (evaluation A σ X v n hX x) =
    evaluation A σ Y (fun i => φ (v i)) n hY x :=
  evaluation_natural_apply A σ X Y φ v n hX hY x
example : φ.comp (evaluation A σ X v n hX) =
    evaluation A σ Y (fun i => φ (v i)) n hY := evaluation_natural A σ X Y φ v n hX hY

example : unitizationMap A X Y φ 0 = 0 := map_zero _
example : unitizationMap A X Y φ 1 = 1 := map_one _
example (a : A) : unitizationMap A X Y φ (algebraMap A (Unitization A X) a) =
    algebraMap A (Unitization A Y) a := (unitizationMap A X Y φ).commutes a
example (z w : Unitization A X) : unitizationMap A X Y φ (z + w) =
    unitizationMap A X Y φ z + unitizationMap A X Y φ w := map_add _ _ _
example (z w : Unitization A X) : unitizationMap A X Y φ (z * w) =
    unitizationMap A X Y φ z * unitizationMap A X Y φ w := map_mul _ _ _
example (a : A) (z : Unitization A X) : unitizationMap A X Y φ (a • z) =
    a • unitizationMap A X Y φ z := map_smul _ _ _
example : Type (max uA uσ) := quotient A σ n
example : Type (max uA uX) := Unitization A X
example : Type (max uA uY) := Unitization A Y
end VasiuICM.TruncatedPolynomialNilEvaluation.TargetConsumer

set_option pp.universes true
set_option pp.explicit true
#check @VasiuICM.TruncatedPolynomialNilEvaluation.unitizationMap
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.unitizationMap
#check @VasiuICM.TruncatedPolynomialNilEvaluation.unitizationMap_apply
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.unitizationMap_apply
#check @VasiuICM.TruncatedPolynomialNilEvaluation.unitizationMap_inr
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.unitizationMap_inr
#check @VasiuICM.TruncatedPolynomialNilEvaluation.unitizationMap_snd
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.unitizationMap_snd
#check @VasiuICM.TruncatedPolynomialNilEvaluation.polynomialEval_natural
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.polynomialEval_natural
#check @VasiuICM.TruncatedPolynomialNilEvaluation.ambientEval_natural_apply
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.ambientEval_natural_apply
#check @VasiuICM.TruncatedPolynomialNilEvaluation.ambientEval_natural
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.ambientEval_natural
#check @VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_natural_apply
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_natural_apply
#check @VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_natural
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_natural
