import RequestProject.Reuse.WittCharPRestrictedWindowFirstOrderDerivative
import RequestProject.Reuse.WittCharPRestrictedWindowSquareZeroTangentBridge
import RequestProject.Reuse.TruncatedPolynomialFirstOrderEvaluationFactor
import RequestProject.Reuse.TruncatedPolynomialNilEvaluationTargetNaturality
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
Status: accepted M1910–M1916 source; see
verification/publication-20261107-M1916/STATUS_ERRATUM.json. The original
drafting-status header was replaced comment-only after publication; the
recorded accepted_sha256 refers to the pre-edit bytes at commit de0c8c21.

For the actual square-zero native test X and a finite basis of the EXISTING
chosen tangent at A, the literal first-order evaluation function is bijective.
The proof uses the actual derivative, the identity-on-carrier square-zero
bridge, target naturality, and the two existing Mathlib tensor-basis donors.

There is no Module instance on G_W(X), replacement of native multiplication,
assumed derivative/bijectivity, finite-generation or flatness assumption on X,
higher-order coordinate lift, or full representation theorem. The basis is
an explicit parameter. Its original-hypothesis existence corollary is separate.
-/
noncomputable section
open CategoryTheory TensorProduct
open scoped BigOperators

namespace VasiuICM

-- Isolate the already checked generic donor calculation from normalization
-- of the large native chosen tangent carrier. This adds no new equivalence.
private theorem tensorBasisCoordinate_sum
    {R : Type*} [CommRing R] {M T : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup T] [Module R T]
    {r : ℕ} (b : Module.Basis (Fin r) R T) (i : Fin r → M) :
    ((Finsupp.linearEquivFunOnFinite R M (Fin r)).symm.trans
      (TensorProduct.equivFinsuppOfBasisRight (M := M) b).symm).toFun i =
      ∑ j : Fin r, i j ⊗ₜ[R] b j := by
  change (TensorProduct.equivFinsuppOfBasisRight (M := M) b).symm
    ((Finsupp.linearEquivFunOnFinite R M (Fin r)).symm i) = _
  rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply]
  exact Finsupp.sum_fintype _ _ (fun j => by simp only [TensorProduct.zero_tmul])

private theorem linearAddTransSymm_apply
    {R : Type*} [CommRing R] {M T N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup T] [Module R T] [AddCommGroup N]
    (E : M ≃ₗ[R] T) (β : N ≃+ T) (i : M) :
    (E.toAddEquiv.trans β.symm).toFun i = β.symm.toFun (E.toFun i) := rfl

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
-- The actual test and the base share uA, exactly as the derivative donor.
variable (X : AugmentationNilAlgebra.{uA,uA} A)
  (hmul : ∀ x y : X, x * y = 0)
local instance charXFirstOrderCoordinate : CharP (Unitization A X) p :=
  VasiuNilpotentSplitTest.characteristic A X p
local instance charWrappedXFirstOrderCoordinate :
    CharP (Unitization A (VasiuSquareZeroModule.Carrier X)) p :=
  VasiuNilpotentSplitTest.characteristic A (VasiuSquareZeroModule.Carrier X) p
local instance charAFirstOrderCoordinate :
    CharP (Unitization A (VasiuSquareZeroModule.Carrier A)) p :=
  VasiuNilpotentSplitTest.characteristic A (VasiuSquareZeroModule.Carrier A) p

private theorem actualFirstOrderEvaluationBridge :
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


/-- Readback of actual native-X evaluation through the existing additive tensor
bridge. The finite family need not be a basis. Native multiplication is retained;
the augmentation-square-zero bound is derived from its supplied law. -/
theorem wittCharPRestrictedWindowFirstOrderValue_evaluation_squareZero_tensor :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge;
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    X W.quotient_projective;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    A W.quotient_projective;
  let source := wittCharPModuleChosenTangent p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    A W.quotient_projective;
  let G : AugmentationNilAlgebra.{uA,uA} A ⥤ AddCommGrpCat.{max uA uP} :=
    (wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj W;
  let β : G.obj X ≃+ X ⊗[A] source :=
    wittCharPRestrictedWindowSquareZeroTensorAddEquiv p A k ρ hρ n hn W X hmul;
  ∀ (r : ℕ) (i : Fin r → X) (b : Fin r → source),
    β.toFun
      ((G.map
        (X := TruncatedPolynomialNilAlgebra.finiteObject A r 1) (Y := X)
        (TruncatedPolynomialNilEvaluation.evaluation A (Fin r) X i 1
          (TruncatedPolynomialNilEvaluation.augmentation_square_zero_of_mul_zero
            A X hmul))).hom
      (wittCharPRestrictedWindowFirstOrderValue p A k ρ hρ n hn W r b)) =
      ∑ j : Fin r, i j ⊗ₜ[A] b j := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    X W.quotient_projective
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    A W.quotient_projective
  intro source G β r i b
  let target := wittCharPModuleChosenTangent p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    X W.quotient_projective
  let α : target ≃ₗ[A] X ⊗[A] source :=
    wittCharPModuleChosenTangentTensorAtBaseEquiv p A k ρ hρ n hn
      W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
      X W.quotient_projective
  have hbridge := actualFirstOrderEvaluationBridge p A k ρ hρ n hn W X hmul r i
    (wittCharPRestrictedWindowFirstOrderValue p A k ρ hρ n hn W r b)
  have hderivative := wittCharPRestrictedWindowFirstOrderValue_evaluation_tensor
    p A k ρ hρ n hn W X r i b
  exact (congrArg (fun z : target => α.toFun z) hbridge).trans hderivative

/-- Additive coordinates, obtained by composing EXISTING equivalences.
The codomain has only its native additive group; no scalar action is installed. -/
def wittCharPRestrictedWindowFirstOrderCoordinateAddEquiv :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge;
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    X W.quotient_projective;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    A W.quotient_projective;
  let source := wittCharPModuleChosenTangent p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    A W.quotient_projective;
  ∀ (r : ℕ) (b : Module.Basis (Fin r) A source),
    (Fin r → X) ≃+ ((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj W).obj X := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    X W.quotient_projective
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    A W.quotient_projective
  intro source r b
  let E : (Fin r → X) ≃ₗ[A] X ⊗[A] source :=
    (Finsupp.linearEquivFunOnFinite A X (Fin r)).symm.trans
      (TensorProduct.equivFinsuppOfBasisRight (M := X) b).symm
  exact E.toAddEquiv.trans
    (wittCharPRestrictedWindowSquareZeroTensorAddEquiv p A k ρ hρ n hn W X hmul).symm

/-- Forward readback is the literal actual G_W map of the evaluation into X,
applied to the prescribed first-order value of the given native tangent basis. -/
theorem wittCharPRestrictedWindowFirstOrderCoordinateAddEquiv_apply :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge;
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    X W.quotient_projective;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    A W.quotient_projective;
  let source := wittCharPModuleChosenTangent p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    A W.quotient_projective;
  ∀ (r : ℕ) (b : Module.Basis (Fin r) A source) (i : Fin r → X),
    (wittCharPRestrictedWindowFirstOrderCoordinateAddEquiv p A k ρ hρ n hn W X hmul r b).toFun i =
      ((((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj W).map
        (X := TruncatedPolynomialNilAlgebra.finiteObject A r 1) (Y := X)
        (TruncatedPolynomialNilEvaluation.evaluation A (Fin r) X i 1
          (TruncatedPolynomialNilEvaluation.augmentation_square_zero_of_mul_zero
            A X hmul))).hom
      (wittCharPRestrictedWindowFirstOrderValue p A k ρ hρ n hn W r b)) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    X W.quotient_projective
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    A W.quotient_projective
  intro source r b i
  let E : (Fin r → X) ≃ₗ[A] X ⊗[A] source :=
    (Finsupp.linearEquivFunOnFinite A X (Fin r)).symm.trans
      (TensorProduct.equivFinsuppOfBasisRight (M := X) b).symm
  let β : ((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj W).obj X ≃+ X ⊗[A] source :=
    wittCharPRestrictedWindowSquareZeroTensorAddEquiv p A k ρ hρ n hn W X hmul
  have hE : E.toFun i = ∑ j : Fin r, i j ⊗ₜ[A] b j :=
    tensorBasisCoordinate_sum b i
  have heval : β.toFun ((((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj W).map
        (X := TruncatedPolynomialNilAlgebra.finiteObject A r 1) (Y := X)
        (TruncatedPolynomialNilEvaluation.evaluation A (Fin r) X i 1
          (TruncatedPolynomialNilEvaluation.augmentation_square_zero_of_mul_zero
            A X hmul))).hom
      (wittCharPRestrictedWindowFirstOrderValue p A k ρ hρ n hn W r b)) = E.toFun i :=
    (wittCharPRestrictedWindowFirstOrderValue_evaluation_squareZero_tensor
      p A k ρ hρ n hn W X hmul r i b).trans hE.symm
  let z : ((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj W).obj X :=
    (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj W).map
        (X := TruncatedPolynomialNilAlgebra.finiteObject A r 1) (Y := X)
        (TruncatedPolynomialNilEvaluation.evaluation A (Fin r) X i 1
          (TruncatedPolynomialNilEvaluation.augmentation_square_zero_of_mul_zero
            A X hmul))).hom
      (wittCharPRestrictedWindowFirstOrderValue p A k ρ hρ n hn W r b)
  let C : (Fin r → X) ≃+
      ((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
        p A k ρ hρ n hn).obj W).obj X :=
    wittCharPRestrictedWindowFirstOrderCoordinateAddEquiv p A k ρ hρ n hn W X hmul r b
  have hCeq : C = E.toAddEquiv.trans β.symm := rfl
  have hC : C.toFun i = β.symm.toFun (E.toFun i) :=
    (congrArg (fun c : (Fin r → X) ≃+
      ((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
        p A k ρ hρ n hn).obj W).obj X => c.toFun i) hCeq).trans
      (linearAddTransSymm_apply E β i)
  have hback : β.symm.toFun (E.toFun i) = z := by
    calc
      β.symm.toFun (E.toFun i) = β.symm.toFun (β.toFun z) :=
        congrArg β.symm.toFun heval.symm
      _ = z := β.symm_apply_apply z
  exact hC.trans hback

/-- Explicit inverse: apply the existing tensor bridge, take the existing right
basis Finsupp, then view it as a function. No inverse is chosen from surjectivity. -/
theorem wittCharPRestrictedWindowFirstOrderCoordinateAddEquiv_symm_apply :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge;
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    X W.quotient_projective;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    A W.quotient_projective;
  let source := wittCharPModuleChosenTangent p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    A W.quotient_projective;
  ∀ (r : ℕ) (b : Module.Basis (Fin r) A source)
    (z : ((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj W).obj X),
    (wittCharPRestrictedWindowFirstOrderCoordinateAddEquiv p A k ρ hρ n hn W X hmul r b).symm z =
      fun j => TensorProduct.equivFinsuppOfBasisRight b
        (wittCharPRestrictedWindowSquareZeroTensorAddEquiv p A k ρ hρ n hn W X hmul z) j := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    X W.quotient_projective
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    A W.quotient_projective
  intro source r b z
  rfl

/-- The requested actual first-order function is bijective, including rank zero.
All derivative and comparison identities are conclusions proved above, not premises. -/
theorem wittCharPRestrictedWindowFirstOrderValue_evaluation_squareZero_bijective :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge;
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    X W.quotient_projective;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    A W.quotient_projective;
  let source := wittCharPModuleChosenTangent p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    A W.quotient_projective;
  ∀ (r : ℕ) (b : Module.Basis (Fin r) A source),
    Function.Bijective (fun i : Fin r → X =>
      ((((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj W).map
        (X := TruncatedPolynomialNilAlgebra.finiteObject A r 1) (Y := X)
        (TruncatedPolynomialNilEvaluation.evaluation A (Fin r) X i 1
          (TruncatedPolynomialNilEvaluation.augmentation_square_zero_of_mul_zero
            A X hmul))).hom
      (wittCharPRestrictedWindowFirstOrderValue p A k ρ hρ n hn W r b))) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    X W.quotient_projective
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    A W.quotient_projective
  intro source r b
  let C : (Fin r → X) ≃+ ((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj W).obj X :=
    wittCharPRestrictedWindowFirstOrderCoordinateAddEquiv p A k ρ hρ n hn W X hmul r b
  have hfun : (fun i : Fin r → X =>
      ((((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj W).map
        (X := TruncatedPolynomialNilAlgebra.finiteObject A r 1) (Y := X)
        (TruncatedPolynomialNilEvaluation.evaluation A (Fin r) X i 1
          (TruncatedPolynomialNilEvaluation.augmentation_square_zero_of_mul_zero
            A X hmul))).hom
      (wittCharPRestrictedWindowFirstOrderValue p A k ρ hρ n hn W r b))) = fun i => C i := by
    funext i
    exact (wittCharPRestrictedWindowFirstOrderCoordinateAddEquiv_apply
      p A k ρ hρ n hn W X hmul r b i).symm
  rw [hfun]
  exact C.bijective

end VasiuICM

-- Future focused requests, not evidence of a compiler run.
set_option pp.universes true
set_option pp.explicit false
set_option pp.maxSteps 100000
set_option pp.proofs true
set_option pp.fullNames true
#check @VasiuICM.wittCharPRestrictedWindowFirstOrderValue_evaluation_squareZero_tensor
#print axioms VasiuICM.wittCharPRestrictedWindowFirstOrderValue_evaluation_squareZero_tensor
#check @VasiuICM.wittCharPRestrictedWindowFirstOrderCoordinateAddEquiv
#print axioms VasiuICM.wittCharPRestrictedWindowFirstOrderCoordinateAddEquiv
#check @VasiuICM.wittCharPRestrictedWindowFirstOrderCoordinateAddEquiv_apply
#print axioms VasiuICM.wittCharPRestrictedWindowFirstOrderCoordinateAddEquiv_apply
#check @VasiuICM.wittCharPRestrictedWindowFirstOrderCoordinateAddEquiv_symm_apply
#print axioms VasiuICM.wittCharPRestrictedWindowFirstOrderCoordinateAddEquiv_symm_apply
#check @VasiuICM.wittCharPRestrictedWindowFirstOrderValue_evaluation_squareZero_bijective
#print axioms VasiuICM.wittCharPRestrictedWindowFirstOrderValue_evaluation_squareZero_bijective
