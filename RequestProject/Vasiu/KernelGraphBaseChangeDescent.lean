import RequestProject.Vasiu.KernelGraphBaseChangeCongruence
import RequestProject.Verified.FpqcMorphismDescentGeneral
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! Universal invariant descent for the literal base change of a finite
étale surjective graph quotient. No flatness restriction on the new base,
new invariant algebra, or independently supplied quotient comparison is used. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
variable {X Y T Z : Scheme} (q : X ⟶ Y) (t : T ⟶ Y)
variable {I : Type} (a : I → (X ⟶ X)) (ha : ∀ i, a i ≫ q = q)
variable (l : I → (X ⟶ pullback q q))
variable (hf : ∀ i, l i ≫ pullback.fst q q = 𝟙 X)
variable (hs : ∀ i, l i ≫ pullback.snd q q = a i)
variable [IsIso (Sigma.desc l)] [IsFinite q] [Etale q] [Surjective q]

include hf hs in
theorem kernelGraphBaseChange_descent
    (f : pullback q t ⟶ Z)
    (hinv : ∀ i, kernelGraphBaseChangeAction q t a ha i ≫ f = f) :
    ∃! g : T ⟶ Z, pullback.snd q t ≫ g = f := by
  apply FpqcDescent.descendsMorphismsAlong_of_isAffineHom_of_general_target
    (pullback.snd q t) f
  exact kernelGraphBaseChange_invariant_congruence q t a ha l hf hs f hinv
    (pullback.fst (pullback.snd q t) (pullback.snd q t))
    (pullback.snd (pullback.snd q t) (pullback.snd q t))
    (pullback.condition)

#print axioms kernelGraphBaseChange_descent
end VasiuICM
