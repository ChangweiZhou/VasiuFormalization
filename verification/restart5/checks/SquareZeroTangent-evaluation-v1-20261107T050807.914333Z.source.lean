import RequestProject.Reuse.WittCharPRestrictedWindowSquareZeroTangentBridge
import RequestProject.Reuse.TruncatedPolynomialFirstOrderEvaluationFactor
import RequestProject.Reuse.TruncatedPolynomialNilEvaluationTargetNaturality

/- SOURCE-ONLY CONSUMER. Not compiled. This checks the exact actual-evaluation
seam needed before using the existing first-order derivative at I := X.
It does not import, assume acceptance of, or reprove that pending derivative. -/
noncomputable section
open CategoryTheory TensorProduct

namespace VasiuICM.SquareZeroEvaluationNativeBoundary
universe uA uk uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ) ^ n = ⊥)
variable (W : WeakFrameWindow.{uA,uP}
  (wittCharPRestrictedSubring p A k ρ hρ n hn)
  (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
  (wittCharPRestrictedFrobenius p A k ρ hρ n hn)
  (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))
-- Deliberately common uA, matching the derivative and rank-one donors.
variable (X : AugmentationNilAlgebra.{uA,uA} A)
  (hmul : ∀ x y : X, x * y = 0)
local instance charXSquareZeroEvaluationConsumer : CharP (Unitization A X) p :=
  VasiuNilpotentSplitTest.characteristic A X p
local instance charWrappedXSquareZeroEvaluationConsumer :
    CharP (Unitization A (VasiuSquareZeroModule.Carrier X)) p :=
  VasiuNilpotentSplitTest.characteristic A (VasiuSquareZeroModule.Carrier X) p
local instance charASquareZeroEvaluationConsumer :
    CharP (Unitization A (VasiuSquareZeroModule.Carrier A)) p :=
  VasiuNilpotentSplitTest.characteristic A (VasiuSquareZeroModule.Carrier A) p


theorem actual_evaluation_bridge :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge;
  ∀ (r : ℕ) (i : Fin r → X)
    (z : ((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj W).obj
      (TruncatedPolynomialNilAlgebra.finiteObject A r 1)),
    wittCharPRestrictedWindowSquareZeroTangentEquiv p A k ρ hρ n hn W X hmul
      ((((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj W).map
        (X := TruncatedPolynomialNilAlgebra.finiteObject A r 1) (Y := X)
        (TruncatedPolynomialNilEvaluation.evaluation A (Fin r) X i 1
          (TruncatedPolynomialNilEvaluation.augmentation_square_zero_of_mul_zero
            A X hmul))).hom z) =
      (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj W).map
        (X := TruncatedPolynomialNilAlgebra.finiteObject A r 1)
        (Y := squareZeroModuleNilObject A X)
        (TruncatedPolynomialNilEvaluation.evaluation A (Fin r)
          (squareZeroModuleNilObject A X)
          (fun j => VasiuSquareZeroModule.ofModule X (i j)) 1
          (VasiuSquareZeroModule.augmentation_square_zero A X))).hom z := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge
  intro r i z
  let G : AugmentationNilAlgebra.{uA,uA} A ⥤ AddCommGrpCat.{max uA uP} :=
    ((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj W)
  let e : TruncatedPolynomialNilAlgebra.finiteObject A r 1 ⟶ X :=
    TruncatedPolynomialNilEvaluation.evaluation A (Fin r) X i 1
      (TruncatedPolynomialNilEvaluation.augmentation_square_zero_of_mul_zero A X hmul)
  let q : X ⟶ squareZeroModuleNilObject A X :=
    AugmentationNilAlgebra.toSquareZero A X hmul
  let e0 : TruncatedPolynomialNilAlgebra.finiteObject A r 1 ⟶
      squareZeroModuleNilObject A X :=
    TruncatedPolynomialNilEvaluation.evaluation A (Fin r)
      (squareZeroModuleNilObject A X)
      (fun j => VasiuSquareZeroModule.ofModule X (i j)) 1
      (VasiuSquareZeroModule.augmentation_square_zero A X)
  have he : e ≫ q = e0 := by
    exact TruncatedPolynomialNilEvaluation.evaluation_natural A (Fin r)
      X (squareZeroModuleNilObject A X) (AugmentationNilAlgebra.toSquareZero A X hmul)
      i 1 (TruncatedPolynomialNilEvaluation.augmentation_square_zero_of_mul_zero A X hmul)
      (VasiuSquareZeroModule.augmentation_square_zero A X)
  change (G.map q).hom ((G.map e).hom z) = (G.map e0).hom z
  calc
    (G.map q).hom ((G.map e).hom z) = (G.map (e ≫ q)).hom z :=
      (congrArg (fun f => f.hom z) (G.map_comp e q)).symm
    _ = (G.map e0).hom z := by rw [he]

end VasiuICM.SquareZeroEvaluationNativeBoundary

-- Established proof-inclusive compact printer settings. Not executed here.
set_option pp.universes true
set_option pp.explicit false
set_option pp.maxSteps 100000
set_option pp.proofs true
set_option pp.fullNames true
#check @VasiuICM.SquareZeroEvaluationNativeBoundary.actual_evaluation_bridge
#print axioms VasiuICM.SquareZeroEvaluationNativeBoundary.actual_evaluation_bridge
