import RequestProject.Reuse.WittCharPRestrictedWindowFirstOrderValue
import RequestProject.Reuse.TruncatedPolynomialNilEvaluation
import RequestProject.Reuse.WittCharPModuleChosenTangentTensorRankOne

/-!
Status: accepted M1910–M1916 source; see
verification/publication-20261107-M1916/STATUS_ERRATUM.json. The original
drafting-status header was replaced comment-only after publication; the
recorded accepted_sha256 refers to the pre-edit bytes at commit de0c8c21.

The actual first-order evaluation of the actual prescribed finite sum is the
sum of the actual rank-one tangent maps. Under the already chosen tangent
tensor equivalence it becomes the sum of the corresponding pure tensors.

The functor statements use I : Type uA, exactly as the accepted rank-one donor.
There is no basis, bijectivity, general morphism-additivity, representation,
higher-order lift, or additional Module structure on arbitrary G(N).
-/
noncomputable section
open CategoryTheory TensorProduct
open scoped BigOperators

namespace VasiuICM.TruncatedPolynomialNilEvaluation
universe uA uσ uI uN
variable (A : Type uA) [CommRing A] (σ : Type uσ)

/-- The M1903 and M1905 first-order generator terms are definitionally the
same actual ideal class. This reads back the actual evaluation, not a premise. -/
theorem evaluation_firstOrderGenerator
    (N : AugmentationNilAlgebra.{uA,uN} A) (v : σ → N)
    (hN : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A N)) ^ (1 + 1) = ⊥)
    (j : σ) :
    evaluation A σ N v 1 hN (TruncatedPolynomialNilAlgebra.generator A σ j) = v j := by
  exact evaluation_generator A σ N v 1 hN j

/-- Evaluation of a coordinate inclusion is forced by the generator and scalar
readbacks. Neither an equality of evaluations nor a linearity premise is added. -/
theorem evaluation_coordinateInclusion_apply
    (N : AugmentationNilAlgebra.{uA,uN} A) (v : σ → N)
    (hN : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A N)) ^ (1 + 1) = ⊥)
    (j : σ) (a : A) :
    evaluation A σ N v 1 hN
      (TruncatedPolynomialNilAlgebra.coordinateInclusion A σ j
        (VasiuSquareZeroModule.ofModule A a)) = a • v j := by
  rw [TruncatedPolynomialNilAlgebra.coordinateInclusion_ofModule, map_smul,
    evaluation_firstOrderGenerator A σ N v hN j]

/-- Equality of actual nonunital algebra maps, derived pointwise. The right
side is the square-zero embedding of the native A-linear map a ↦ a • i_j.
This algebra-only statement does not impose the later common-universe bound. -/
theorem evaluation_coordinateInclusion_eq_rankOne
    (I : Type uI) [AddCommGroup I] [Module A I] (i : σ → I)
    (hI : (RingHom.ker
      (VasiuNilpotentSplitTest.augmentation A (VasiuSquareZeroModule.Carrier I))) ^
        (1 + 1) = ⊥)
    (j : σ) :
    (evaluation A σ (squareZeroModuleNilObject A I)
      (fun l => VasiuSquareZeroModule.ofModule I (i l)) 1 hI).comp
        (TruncatedPolynomialNilAlgebra.coordinateInclusion A σ j) =
      VasiuSquareZeroModule.map A A I (LinearMap.toSpanSingleton A I (i j)) := by
  ext a
  change A at a
  change evaluation A σ (squareZeroModuleNilObject A I)
      (fun l => VasiuSquareZeroModule.ofModule I (i l)) 1 hI
      (TruncatedPolynomialNilAlgebra.coordinateInclusion A σ j
        (VasiuSquareZeroModule.ofModule A a)) =
    VasiuSquareZeroModule.ofModule I ((LinearMap.toSpanSingleton A I (i j)) a)
  rw [evaluation_coordinateInclusion_apply]
  rfl

end VasiuICM.TruncatedPolynomialNilEvaluation

namespace VasiuICM
universe uA uk uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ) ^ n = ⊥)
variable (X : WeakFrameWindow.{uA,uP}
  (wittCharPRestrictedSubring p A k ρ hρ n hn)
  (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
  (wittCharPRestrictedFrobenius p A k ρ hρ n hn)
  (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))

-- Deliberately common uA. M1908's rank-one theorem is not universe-generalized.
variable (I : Type uA) [AddCommGroup I] [Module A I]
local instance charIFirstOrderDerivative :
    CharP (Unitization A (VasiuSquareZeroModule.Carrier I)) p :=
  VasiuNilpotentSplitTest.characteristic A (VasiuSquareZeroModule.Carrier I) p
local instance charAFirstOrderDerivative :
    CharP (Unitization A (VasiuSquareZeroModule.Carrier A)) p :=
  VasiuNilpotentSplitTest.characteristic A (VasiuSquareZeroModule.Carrier A) p

/-- Literal G-level formula. Only the individual map G(evaluation) is additive;
no additivity of the functor on sets of algebra morphisms is asserted. -/
theorem wittCharPRestrictedWindowFirstOrderValue_evaluation_functor
    (r : ℕ) (i : Fin r → I)
    (b : Fin r → (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj X).obj (squareZeroModuleNilObject A A))) :
    (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj X).map
        (X := TruncatedPolynomialNilAlgebra.finiteObject A r 1)
        (Y := squareZeroModuleNilObject A I)
        (TruncatedPolynomialNilEvaluation.evaluation A (Fin r)
          (squareZeroModuleNilObject A I)
          (fun j => VasiuSquareZeroModule.ofModule I (i j)) 1
          (VasiuSquareZeroModule.augmentation_square_zero A I))).hom
      (wittCharPRestrictedWindowFirstOrderValue p A k ρ hρ n hn X r b) =
    ∑ j, (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj X).map
        (X := squareZeroModuleNilObject A A) (Y := squareZeroModuleNilObject A I)
        (VasiuSquareZeroModule.map A A I (LinearMap.toSpanSingleton A I (i j)))).hom
      (b j) := by
  classical
  let G : AugmentationNilAlgebra.{uA,uA} A ⥤ AddCommGrpCat.{max uA uP} :=
    (wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X
  let e : TruncatedPolynomialNilAlgebra.finiteObject A r 1 ⟶
      squareZeroModuleNilObject A I :=
    TruncatedPolynomialNilEvaluation.evaluation A (Fin r)
      (squareZeroModuleNilObject A I)
      (fun j => VasiuSquareZeroModule.ofModule I (i j)) 1
      (VasiuSquareZeroModule.augmentation_square_zero A I)
  change (G.map e).hom
      (wittCharPRestrictedWindowFirstOrderValue p A k ρ hρ n hn X r b) =
    ∑ j, (G.map
      (X := squareZeroModuleNilObject A A) (Y := squareZeroModuleNilObject A I)
      (VasiuSquareZeroModule.map A A I (LinearMap.toSpanSingleton A I (i j)))).hom
        (b j)
  rw [wittCharPRestrictedWindowFirstOrderValue_eq_sum, map_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  let c : squareZeroModuleNilObject A A ⟶
      TruncatedPolynomialNilAlgebra.finiteObject A r 1 :=
    TruncatedPolynomialNilAlgebra.coordinateInclusion A (Fin r) j
  have hc : c ≫ e =
      VasiuSquareZeroModule.map A A I (LinearMap.toSpanSingleton A I (i j)) := by
    exact TruncatedPolynomialNilEvaluation.evaluation_coordinateInclusion_eq_rankOne
      A (Fin r) I i (VasiuSquareZeroModule.augmentation_square_zero A I) j
  change (G.map e).hom ((G.map c).hom (b j)) = _
  calc
    (G.map e).hom ((G.map c).hom (b j)) = (G.map (c ≫ e)).hom (b j) :=
      (congrArg (fun f => f.hom (b j)) (G.map_comp c e)).symm
    _ = (G.map
        (X := squareZeroModuleNilObject A A) (Y := squareZeroModuleNilObject A I)
        (VasiuSquareZeroModule.map A A I (LinearMap.toSpanSingleton A I (i j)))).hom
          (b j) := by rw [hc]

/-- The same actual G-level formula, with every rank-one term read back as
the existing native chosen tangent map. The source family is actual t_G(A). -/
theorem wittCharPRestrictedWindowFirstOrderValue_evaluation_tangent :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    X.hodge X.ideal_hodge;
  let source := wittCharPModuleChosenTangent p A k ρ hρ n hn
    X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
    A X.quotient_projective;
  let target := wittCharPModuleChosenTangent p A k ρ hρ n hn
    X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
    I X.quotient_projective;
  let rankOne : I → (source →+ target) := fun v =>
    wittCharPModuleChosenTangentMap p A k ρ hρ n hn
      X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
      A I (LinearMap.toSpanSingleton A I v) X.quotient_projective;
  ∀ (r : ℕ) (i : Fin r → I) (b : Fin r → source),
    (show target from
    (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj X).map
        (X := TruncatedPolynomialNilAlgebra.finiteObject A r 1)
        (Y := squareZeroModuleNilObject A I)
        (TruncatedPolynomialNilEvaluation.evaluation A (Fin r)
          (squareZeroModuleNilObject A I)
          (fun j => VasiuSquareZeroModule.ofModule I (i j)) 1
          (VasiuSquareZeroModule.augmentation_square_zero A I))).hom
      (wittCharPRestrictedWindowFirstOrderValue p A k ρ hρ n hn X r b)) =
    ∑ j : Fin r, rankOne (i j) (b j) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    X.hodge X.ideal_hodge
  intro source target rankOne r i b
  exact wittCharPRestrictedWindowFirstOrderValue_evaluation_functor
    p A k ρ hρ n hn X I r i b

/-- Finite-sum readback for the existing chosen alpha and the literal native
rank-one tangent maps. This separates the typed sum calculation from evaluation. -/
theorem wittCharPRestrictedWindowChosenTangentTensor_rankOne_sum :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    X.hodge X.ideal_hodge;
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
    I X.quotient_projective;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
    A X.quotient_projective;
  let source := wittCharPModuleChosenTangent p A k ρ hρ n hn
    X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
    A X.quotient_projective;
  let target := wittCharPModuleChosenTangent p A k ρ hρ n hn
    X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
    I X.quotient_projective;
  let α : target ≃ₗ[A] I ⊗[A] source :=
    wittCharPModuleChosenTangentTensorAtBaseEquiv p A k ρ hρ n hn
      X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
      I X.quotient_projective;
  let rankOne : I → (source →+ target) := fun v =>
    wittCharPModuleChosenTangentMap p A k ρ hρ n hn
      X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
      A I (LinearMap.toSpanSingleton A I v) X.quotient_projective;
  ∀ (r : ℕ) (i : Fin r → I) (b : Fin r → source),
    α.toFun (∑ j : Fin r, rankOne (i j) (b j)) =
      ∑ j : Fin r, i j ⊗ₜ[A] b j := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    X.hodge X.ideal_hodge
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
    I X.quotient_projective
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
    A X.quotient_projective
  intro source target α rankOne r i b
  classical
  have hsum : α.toFun (∑ j : Fin r, rankOne (i j) (b j)) =
      ∑ j : Fin r, α.toFun (rankOne (i j) (b j)) :=
    map_sum α.toLinearMap (fun j : Fin r => rankOne (i j) (b j)) Finset.univ
  apply hsum.trans
  refine Finset.sum_congr rfl ?_
  intro j hj
  exact wittCharPModuleChosenTangentTensorAtBase_rankOne p A k ρ hρ n hn
    X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
    I X.quotient_projective (i j) (b j)

/-- Exact derivative tensor readback under the EXISTING chosen alpha_I.
The quotient Module, coefficient Algebra, and the two chosen tangent Module
actions are installed in the same order as the accepted M1908 donor.
The finite family need not be a basis. The statement includes r = 0. -/
theorem wittCharPRestrictedWindowFirstOrderValue_evaluation_tensor :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    X.hodge X.ideal_hodge;
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
    I X.quotient_projective;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
    A X.quotient_projective;
  let source := wittCharPModuleChosenTangent p A k ρ hρ n hn
    X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
    A X.quotient_projective;
  let target := wittCharPModuleChosenTangent p A k ρ hρ n hn
    X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
    I X.quotient_projective;
  let α : target ≃ₗ[A] I ⊗[A] source :=
    wittCharPModuleChosenTangentTensorAtBaseEquiv p A k ρ hρ n hn
      X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
      I X.quotient_projective;
  ∀ (r : ℕ) (i : Fin r → I) (b : Fin r → source),
    α.toFun ((((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj X).map
        (X := TruncatedPolynomialNilAlgebra.finiteObject A r 1)
        (Y := squareZeroModuleNilObject A I)
        (TruncatedPolynomialNilEvaluation.evaluation A (Fin r)
          (squareZeroModuleNilObject A I)
          (fun j => VasiuSquareZeroModule.ofModule I (i j)) 1
          (VasiuSquareZeroModule.augmentation_square_zero A I))).hom
      (wittCharPRestrictedWindowFirstOrderValue p A k ρ hρ n hn X r b)) =
    ∑ j : Fin r, i j ⊗ₜ[A] b j := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    X.hodge X.ideal_hodge
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
    I X.quotient_projective
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
    A X.quotient_projective
  intro source target α r i b
  have heval := wittCharPRestrictedWindowFirstOrderValue_evaluation_tangent
    p A k ρ hρ n hn X I r i b
  have hsum := wittCharPRestrictedWindowChosenTangentTensor_rankOne_sum
    p A k ρ hρ n hn X I r i b
  exact (congrArg (fun z : target => α.toFun z) heval).trans hsum

end VasiuICM

-- These commands are future focused-check requests, not evidence of a run.
set_option pp.universes true
set_option pp.explicit false
set_option pp.maxSteps 100000
set_option pp.proofs true
set_option pp.fullNames true
#check @VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_firstOrderGenerator
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_firstOrderGenerator
#check @VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_coordinateInclusion_apply
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_coordinateInclusion_apply
#check @VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_coordinateInclusion_eq_rankOne
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_coordinateInclusion_eq_rankOne
#check @VasiuICM.wittCharPRestrictedWindowFirstOrderValue_evaluation_functor
#print axioms VasiuICM.wittCharPRestrictedWindowFirstOrderValue_evaluation_functor
#check @VasiuICM.wittCharPRestrictedWindowFirstOrderValue_evaluation_tangent
#print axioms VasiuICM.wittCharPRestrictedWindowFirstOrderValue_evaluation_tangent
#check @VasiuICM.wittCharPRestrictedWindowChosenTangentTensor_rankOne_sum
#print axioms VasiuICM.wittCharPRestrictedWindowChosenTangentTensor_rankOne_sum
#check @VasiuICM.wittCharPRestrictedWindowFirstOrderValue_evaluation_tensor
#print axioms VasiuICM.wittCharPRestrictedWindowFirstOrderValue_evaluation_tensor
