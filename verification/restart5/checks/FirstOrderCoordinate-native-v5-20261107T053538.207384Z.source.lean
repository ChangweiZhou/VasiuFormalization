import RequestProject.Reuse.WittCharPRestrictedWindowFirstOrderCoordinateBijective

/-!
UNCOMPILED ORIGINAL-TYPE / NATIVE-BODY CONSUMER. These are future focused
obligations, not evidence of successful checking or acceptance. The exact
native source carrier, multiplication, module, chosen cokernel, evaluation,
prescribed finite sum, chosen tangent actions, and AddEquiv constructor are
retained. No new Module instance on the arbitrary G_W(X) is introduced.
-/
noncomputable section
open CategoryTheory TensorProduct
open scoped BigOperators

namespace VasiuICM.FirstOrderCoordinateNativeBoundary
attribute [local instance] NilpotentIdealAugmentation.idealScalarTower
  NilpotentIdealAugmentation.idealCommutingScalars

private def typedCompositeFunction
    {M T N : Type*} [AddCommGroup M] [AddCommGroup T] [AddCommGroup N]
    (E : M ≃+ T) (β : N ≃+ T) : M → N := fun i => β.symm (E i)

private theorem typedCompositeLeftInv
    {M T N : Type*} [AddCommGroup M] [AddCommGroup T] [AddCommGroup N]
    (E : M ≃+ T) (β : N ≃+ T) :
    Function.LeftInverse (fun z => E.symm (β z)) (typedCompositeFunction E β) := by
  intro i
  exact (congrArg E.symm (β.apply_symm_apply (E i))).trans (E.symm_apply_apply i)

private theorem typedCompositeRightInv
    {M T N : Type*} [AddCommGroup M] [AddCommGroup T] [AddCommGroup N]
    (E : M ≃+ T) (β : N ≃+ T) :
    Function.RightInverse (fun z => E.symm (β z)) (typedCompositeFunction E β) := by
  intro z
  exact (congrArg β.symm (E.apply_symm_apply (β z))).trans (β.symm_apply_apply z)

private theorem typedCompositeAdd
    {M T N : Type*} [AddCommGroup M] [AddCommGroup T] [AddCommGroup N]
    (E : M ≃+ T) (β : N ≃+ T) :
    ∀ i j, typedCompositeFunction E β (i + j) =
      typedCompositeFunction E β i + typedCompositeFunction E β j := by
  intro i j
  exact (congrArg β.symm (E.map_add i j)).trans (β.symm.map_add (E i) (E j))

private def typedCompositeEquiv
    {M T N : Type*} [AddCommGroup M] [AddCommGroup T] [AddCommGroup N]
    (E : M ≃+ T) (β : N ≃+ T) : M ≃+ N where
  toFun := typedCompositeFunction E β
  invFun := fun z => E.symm (β z)
  left_inv := typedCompositeLeftInv E β
  right_inv := typedCompositeRightInv E β
  map_add' := typedCompositeAdd E β

private theorem typedCompositeConstructor
    {M T N : Type*} [AddCommGroup M] [AddCommGroup T] [AddCommGroup N]
    (E : M ≃+ T) (β : N ≃+ T) :
    E.trans β.symm = typedCompositeEquiv E β := by
  ext i
  rfl

private theorem typedCompositeFields
    {R : Type*} [CommRing R] {M T N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup T] [Module R T] [AddCommGroup N]
    (E : M ≃ₗ[R] T) (β : N ≃+ T) :
    (E.toAddEquiv.trans β.symm).toFun = (fun i => β.symm (E i)) ∧
    (E.toAddEquiv.trans β.symm).invFun = (fun z => E.symm (β z)) := ⟨rfl, rfl⟩

private theorem inverseLawsFromReadbacks
    {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (C : M ≃+ N) (f : M → N) (g : N → M)
    (hf : ∀ i, C.toFun i = f i) (hg : ∀ z, C.symm z = g z) :
    (∀ i, g (f i) = i) ∧ (∀ z, f (g z) = z) := by
  constructor
  · intro i
    calc
      g (f i) = g (C.toFun i) := congrArg g (hf i).symm
      _ = C.symm (C.toFun i) := (hg _).symm
      _ = i := C.symm_apply_apply i
  · intro z
    calc
      f (g z) = C.toFun (g z) := (hf _).symm
      _ = C.toFun (C.symm z) := congrArg C.toFun (hg z).symm
      _ = z := C.apply_symm_apply z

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

theorem original_type_1 :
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
  exact wittCharPRestrictedWindowFirstOrderValue_evaluation_squareZero_tensor p A k ρ hρ n hn W X hmul

def original_type_2 :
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
  exact wittCharPRestrictedWindowFirstOrderCoordinateAddEquiv p A k ρ hρ n hn W X hmul

theorem original_type_3 :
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
  exact wittCharPRestrictedWindowFirstOrderCoordinateAddEquiv_apply p A k ρ hρ n hn W X hmul

theorem original_type_4 :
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
  exact wittCharPRestrictedWindowFirstOrderCoordinateAddEquiv_symm_apply p A k ρ hρ n hn W X hmul

theorem original_type_5 :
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
  exact wittCharPRestrictedWindowFirstOrderValue_evaluation_squareZero_bijective p A k ρ hρ n hn W X hmul

theorem native_instances :
    (inferInstance : NonUnitalCommRing X) = X.ringStructure ∧
    (inferInstance : AddCommGroup X) = X.ringStructure.toAddCommGroup ∧
    (inferInstance : Module A X) = X.moduleStructure ∧
    (inferInstance : IsScalarTower A X X) = X.scalarTower ∧
    (inferInstance : SMulCommClass A X X) = X.commutingScalars := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

include hmul in
theorem native_bound_and_multiplication :
    (∀ x y : X, x * y = 0) ∧
    (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) ^ (1 + 1) = ⊥ := by
  exact ⟨hmul,
    TruncatedPolynomialNilEvaluation.augmentation_square_zero_of_mul_zero A X hmul⟩

theorem native_functor_object_carrier :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge;
  (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj W).obj X : Type (max uA uP)) =
    wittCharPUnitizationChosenCokernel p A k ρ hρ n hn X X.nilpotent
      W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span W.quotient_projective := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge
  rfl

theorem native_chosen_cokernel_body :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge;
  wittCharPUnitizationChosenCokernel p A k ρ hρ n hn X X.nilpotent
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span W.quotient_projective =
  wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn
    X (Classical.choose X.nilpotent) (Classical.choose_spec X.nilpotent)
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span W.quotient_projective := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge
  rfl

theorem chosen_module_bodies :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge;
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  (wittCharPModuleChosenTangentModule p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span X W.quotient_projective) = ((wittCharPModuleChosenTangentEquiv p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span X W.quotient_projective).trans (wittCharPModuleTangentEquiv p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span X W.quotient_projective)).module A ∧
  (wittCharPModuleChosenTangentModule p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span A W.quotient_projective) = ((wittCharPModuleChosenTangentEquiv p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span A W.quotient_projective).trans (wittCharPModuleTangentEquiv p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span A W.quotient_projective)).module A := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  exact ⟨rfl, rfl⟩

theorem chosen_module_instances :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge;
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span X W.quotient_projective;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span A W.quotient_projective;
  (inferInstance : Module A (wittCharPModuleChosenTangent p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span X W.quotient_projective)) = (wittCharPModuleChosenTangentModule p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span X W.quotient_projective) ∧
  (inferInstance : Module A (wittCharPModuleChosenTangent p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span A W.quotient_projective)) = (wittCharPModuleChosenTangentModule p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span A W.quotient_projective) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span X W.quotient_projective
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span A W.quotient_projective
  exact ⟨rfl, rfl⟩

theorem chosen_source_scalar_action :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge;
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span A W.quotient_projective;
  ∀ (a : A) (z : wittCharPModuleChosenTangent p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span A W.quotient_projective),
  a • z = wittCharPModuleChosenTangentMap p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    A A (a • (LinearMap.id : A →ₗ[A] A)) W.quotient_projective z := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span A W.quotient_projective
  intro a z
  exact wittCharPModuleChosenTangentModule_smul p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    A W.quotient_projective a z

theorem chosen_alpha_body :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge;
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span X W.quotient_projective;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span A W.quotient_projective;
  (wittCharPModuleChosenTangentTensorAtBaseEquiv p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span X W.quotient_projective) =
    (wittCharPModuleChosenTangentLinearEquiv p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span X W.quotient_projective).trans ((wittCharPModuleChosenTangentAtBaseEquiv p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span W.quotient_projective).symm.lTensor X) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span X W.quotient_projective
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span A W.quotient_projective
  rfl

theorem tensor_comparison_body :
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
  wittCharPRestrictedWindowSquareZeroTensorAddEquiv p A k ρ hρ n hn W X hmul =
    (wittCharPRestrictedWindowSquareZeroTangentEquiv p A k ρ hρ n hn W X hmul).trans
      ((wittCharPModuleChosenTangentLinearEquiv p A k ρ hρ n hn
        W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span X W.quotient_projective).trans
        ((wittCharPModuleChosenTangentAtBaseEquiv p A k ρ hρ n hn
          W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span W.quotient_projective).symm.lTensor X)).toAddEquiv := by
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
  rfl

theorem prescribed_value_body :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge;
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    A W.quotient_projective;
  let source := wittCharPModuleChosenTangent p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    A W.quotient_projective;
  ∀ (r : ℕ) (b : Module.Basis (Fin r) A source),
    wittCharPRestrictedWindowFirstOrderValue p A k ρ hρ n hn W r b =
      ∑ j : Fin r,
        (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
          p A k ρ hρ n hn).obj W).map
          (X := squareZeroModuleNilObject A A)
          (Y := TruncatedPolynomialNilAlgebra.finiteObject A r 1)
          (TruncatedPolynomialNilAlgebra.coordinateInclusion A (Fin r) j)).hom (b j) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    A W.quotient_projective
  intro source r b
  exact wittCharPRestrictedWindowFirstOrderValue_eq_sum p A k ρ hρ n hn W r b

theorem native_evaluation_map_body :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge;
  ∀ (r : ℕ) (i : Fin r → X),
    (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj W).map
      (X := TruncatedPolynomialNilAlgebra.finiteObject A r 1) (Y := X)
      (TruncatedPolynomialNilEvaluation.evaluation A (Fin r) X i 1
        (TruncatedPolynomialNilEvaluation.augmentation_square_zero_of_mul_zero A X hmul))).hom =
      wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn
        (TruncatedPolynomialNilAlgebra.finiteObject A r 1)
        (TruncatedPolynomialNilAlgebra.finiteObject A r 1).nilpotent
        W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
        X X.nilpotent
        (TruncatedPolynomialNilEvaluation.evaluation A (Fin r) X i 1
          (TruncatedPolynomialNilEvaluation.augmentation_square_zero_of_mul_zero A X hmul))
        W.quotient_projective := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge
  intro r i
  exact wittCharPAugmentationNilFunctor_map_hom p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    (TruncatedPolynomialNilAlgebra.finiteObject A r 1) X
    (TruncatedPolynomialNilEvaluation.evaluation A (Fin r) X i 1
      (TruncatedPolynomialNilEvaluation.augmentation_square_zero_of_mul_zero A X hmul))
    W.quotient_projective

theorem evaluation_generator (r : ℕ) (i : Fin r → X) (j : Fin r) :
    TruncatedPolynomialNilEvaluation.evaluation A (Fin r) X i 1
      (TruncatedPolynomialNilEvaluation.augmentation_square_zero_of_mul_zero A X hmul)
      (TruncatedPolynomialNilAlgebra.generator A (Fin r) j) = i j := by
  exact TruncatedPolynomialNilEvaluation.evaluation_firstOrderGenerator A (Fin r) X i
    (TruncatedPolynomialNilEvaluation.augmentation_square_zero_of_mul_zero A X hmul) j

theorem coordinate_equiv_body :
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
    wittCharPRestrictedWindowFirstOrderCoordinateAddEquiv p A k ρ hρ n hn W X hmul r b =
      ((Finsupp.linearEquivFunOnFinite A X (Fin r)).symm.trans
      (TensorProduct.equivFinsuppOfBasisRight (M := X) b).symm).toAddEquiv.trans
        (wittCharPRestrictedWindowSquareZeroTensorAddEquiv p A k ρ hρ n hn W X hmul).symm := by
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
  rfl

theorem tensor_donor_body :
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
    TensorProduct.equivFinsuppOfBasisRight (M := X) b =
      (LinearEquiv.lTensor X b.repr).trans
        (TensorProduct.finsuppScalarRight A A X (Fin r)) := by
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
  rfl

theorem coordinate_equiv_constructor :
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
    let E : (Fin r → X) ≃ₗ[A] X ⊗[A] source :=
      ((Finsupp.linearEquivFunOnFinite A X (Fin r)).symm.trans
      (TensorProduct.equivFinsuppOfBasisRight (M := X) b).symm);
    let β : ((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj W).obj X ≃+ X ⊗[A] source :=
      wittCharPRestrictedWindowSquareZeroTensorAddEquiv p A k ρ hρ n hn W X hmul;
    wittCharPRestrictedWindowFirstOrderCoordinateAddEquiv p A k ρ hρ n hn W X hmul r b =
      typedCompositeEquiv E.toAddEquiv β := by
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
  intro source r b E β
  exact typedCompositeConstructor E.toAddEquiv β

theorem coordinate_equiv_function_fields :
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
    let E : (Fin r → X) ≃ₗ[A] X ⊗[A] source :=
      ((Finsupp.linearEquivFunOnFinite A X (Fin r)).symm.trans
      (TensorProduct.equivFinsuppOfBasisRight (M := X) b).symm);
    let β : ((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj W).obj X ≃+ X ⊗[A] source :=
      wittCharPRestrictedWindowSquareZeroTensorAddEquiv p A k ρ hρ n hn W X hmul;
    let C := wittCharPRestrictedWindowFirstOrderCoordinateAddEquiv p A k ρ hρ n hn W X hmul r b;
    C.toFun = (fun i => β.symm (E i)) ∧
      C.invFun = (fun z => E.symm (β z)) := by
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
  intro source r b E β C
  have hCeq : C = E.toAddEquiv.trans β.symm := rfl
  rw [hCeq]
  exact typedCompositeFields E β

theorem coordinate_equiv_inverse_laws_and_add :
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
    let C := wittCharPRestrictedWindowFirstOrderCoordinateAddEquiv p A k ρ hρ n hn W X hmul r b;
    (∀ i, C.symm (C i) = i) ∧
      (∀ z, C (C.symm z) = z) ∧
      (∀ i j, C (i + j) = C i + C j) := by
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
  intro source r b C
  exact ⟨C.symm_apply_apply, C.apply_symm_apply, C.map_add⟩

theorem inverse_coordinate_contraction :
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
  let β : ((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj W).obj X ≃+ X ⊗[A] source :=
    wittCharPRestrictedWindowSquareZeroTensorAddEquiv p A k ρ hρ n hn W X hmul;
  ∀ (r : ℕ) (b : Module.Basis (Fin r) A source)
    (z : ((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj W).obj X) (j : Fin r),
    (wittCharPRestrictedWindowFirstOrderCoordinateAddEquiv p A k ρ hρ n hn W X hmul r b).symm z j =
      TensorProduct.rid A X ((b.coord j).lTensor X
        (β.toFun z)) := by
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
  intro source β r b z j
  have hi := wittCharPRestrictedWindowFirstOrderCoordinateAddEquiv_symm_apply
    p A k ρ hρ n hn W X hmul r b z
  exact (congrFun hi j).trans
    (TensorProduct.equivFinsuppOfBasisRight_apply b (β.toFun z) j)

theorem actual_function_left_inverse :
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
    (fun j => TensorProduct.equivFinsuppOfBasisRight b
      (wittCharPRestrictedWindowSquareZeroTensorAddEquiv p A k ρ hρ n hn W X hmul
        ((((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj W).map
        (X := TruncatedPolynomialNilAlgebra.finiteObject A r 1) (Y := X)
        (TruncatedPolynomialNilEvaluation.evaluation A (Fin r) X i 1
          (TruncatedPolynomialNilEvaluation.augmentation_square_zero_of_mul_zero
            A X hmul))).hom
      (wittCharPRestrictedWindowFirstOrderValue p A k ρ hρ n hn W r b))) j) = i := by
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
  let C : (Fin r → X) ≃+ ((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj W).obj X :=
    wittCharPRestrictedWindowFirstOrderCoordinateAddEquiv p A k ρ hρ n hn W X hmul r b
  let f : (Fin r → X) → ((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj W).obj X := fun i =>
    ((((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj W).map
        (X := TruncatedPolynomialNilAlgebra.finiteObject A r 1) (Y := X)
        (TruncatedPolynomialNilEvaluation.evaluation A (Fin r) X i 1
          (TruncatedPolynomialNilEvaluation.augmentation_square_zero_of_mul_zero
            A X hmul))).hom
      (wittCharPRestrictedWindowFirstOrderValue p A k ρ hρ n hn W r b))
  let g : ((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj W).obj X → (Fin r → X) := fun z j =>
    TensorProduct.equivFinsuppOfBasisRight b
      (wittCharPRestrictedWindowSquareZeroTensorAddEquiv p A k ρ hρ n hn W X hmul z) j
  have hf : ∀ i, C.toFun i = f i := fun i =>
    wittCharPRestrictedWindowFirstOrderCoordinateAddEquiv_apply
      p A k ρ hρ n hn W X hmul r b i
  have hg : ∀ z, C.symm z = g z := fun z =>
    wittCharPRestrictedWindowFirstOrderCoordinateAddEquiv_symm_apply
      p A k ρ hρ n hn W X hmul r b z
  exact (inverseLawsFromReadbacks C f g hf hg).1 i

theorem actual_function_right_inverse :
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
    let i : Fin r → X := (fun j => TensorProduct.equivFinsuppOfBasisRight b
        (wittCharPRestrictedWindowSquareZeroTensorAddEquiv p A k ρ hρ n hn W X hmul z) j);
    ((((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj W).map
        (X := TruncatedPolynomialNilAlgebra.finiteObject A r 1) (Y := X)
        (TruncatedPolynomialNilEvaluation.evaluation A (Fin r) X i 1
          (TruncatedPolynomialNilEvaluation.augmentation_square_zero_of_mul_zero
            A X hmul))).hom
      (wittCharPRestrictedWindowFirstOrderValue p A k ρ hρ n hn W r b)) = z := by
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
  intro source r b z i
  let C : (Fin r → X) ≃+ ((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj W).obj X :=
    wittCharPRestrictedWindowFirstOrderCoordinateAddEquiv p A k ρ hρ n hn W X hmul r b
  let f : (Fin r → X) → ((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj W).obj X := fun i =>
    ((((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj W).map
        (X := TruncatedPolynomialNilAlgebra.finiteObject A r 1) (Y := X)
        (TruncatedPolynomialNilEvaluation.evaluation A (Fin r) X i 1
          (TruncatedPolynomialNilEvaluation.augmentation_square_zero_of_mul_zero
            A X hmul))).hom
      (wittCharPRestrictedWindowFirstOrderValue p A k ρ hρ n hn W r b))
  let g : ((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj W).obj X → (Fin r → X) := fun z j =>
    TensorProduct.equivFinsuppOfBasisRight b
      (wittCharPRestrictedWindowSquareZeroTensorAddEquiv p A k ρ hρ n hn W X hmul z) j
  have hf : ∀ i, C.toFun i = f i := fun i =>
    wittCharPRestrictedWindowFirstOrderCoordinateAddEquiv_apply
      p A k ρ hρ n hn W X hmul r b i
  have hg : ∀ z, C.symm z = g z := fun z =>
    wittCharPRestrictedWindowFirstOrderCoordinateAddEquiv_symm_apply
      p A k ρ hρ n hn W X hmul r b z
  exact (inverseLawsFromReadbacks C f g hf hg).2 z

theorem rank_zero_actual_bijective :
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
  ∀ (b : Module.Basis (Fin 0) A source),
    Function.Bijective (fun i : Fin 0 → X =>
      ((((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj W).map
        (X := TruncatedPolynomialNilAlgebra.finiteObject A 0 1) (Y := X)
        (TruncatedPolynomialNilEvaluation.evaluation A (Fin 0) X i 1
          (TruncatedPolynomialNilEvaluation.augmentation_square_zero_of_mul_zero
            A X hmul))).hom
      (wittCharPRestrictedWindowFirstOrderValue p A k ρ hρ n hn W 0 b))) := by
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
  intro source b
  exact wittCharPRestrictedWindowFirstOrderValue_evaluation_squareZero_bijective
    p A k ρ hρ n hn W X hmul 0 b

/- Raw source and evaluator readbacks. Only the existing ideal scalar
compatibilities are activated; X keeps its original native structures. -/
attribute [local instance] NilpotentIdealAugmentation.idealScalarTower
  NilpotentIdealAugmentation.idealCommutingScalars

theorem finite_carrier (r : ℕ) :
    ((TruncatedPolynomialNilAlgebra.finiteObject A r 1) : Type uA) =
    ↥(Ideal.map
      (Ideal.Quotient.mk
        ((Ideal.span (Set.range (MvPolynomial.X : Fin r → MvPolynomial (Fin r) A))) ^ 2))
      (Ideal.span (Set.range (MvPolynomial.X : Fin r → MvPolynomial (Fin r) A)))) := rfl

theorem finite_instances (r : ℕ) :
  let J : Ideal (MvPolynomial (Fin r) A) :=
    Ideal.span (Set.range (MvPolynomial.X : Fin r → MvPolynomial (Fin r) A));
  let K : Ideal (MvPolynomial (Fin r) A ⧸ J ^ 2) :=
    Ideal.map (Ideal.Quotient.mk (J ^ 2)) J;
  (inferInstance : NonUnitalCommRing (TruncatedPolynomialNilAlgebra.finiteObject A r 1)) =
    (inferInstance : NonUnitalCommRing K) ∧
  (inferInstance : Module A (TruncatedPolynomialNilAlgebra.finiteObject A r 1)) =
    (inferInstance : Module A K) := by
  intro J K
  exact ⟨rfl, rfl⟩

/-- The actual native-X evaluator is the quotient lift of native aeval,
followed by Unitization.snd. Its bound is derived from hmul, not assumed. -/
theorem evaluation_body (r : ℕ) (i : Fin r → X) :
  let J : Ideal (MvPolynomial (Fin r) A) :=
    Ideal.span (Set.range (MvPolynomial.X : Fin r → MvPolynomial (Fin r) A));
  let K : Ideal (MvPolynomial (Fin r) A ⧸ J ^ 2) :=
    Ideal.map (Ideal.Quotient.mk (J ^ 2)) J;
  (fun z : K => TruncatedPolynomialNilEvaluation.evaluation A (Fin r) X i 1
    (TruncatedPolynomialNilEvaluation.augmentation_square_zero_of_mul_zero A X hmul) z) =
  (fun z : K =>
    ((Ideal.Quotient.liftₐ (J ^ 2)
      (MvPolynomial.aeval (fun j => (i j : Unitization A X)))
      (TruncatedPolynomialNilEvaluation.polynomialEval_power_zero A (Fin r) X i 1
        (TruncatedPolynomialNilEvaluation.augmentation_square_zero_of_mul_zero A X hmul)))
      (z : MvPolynomial (Fin r) A ⧸ J ^ 2)).snd) := by
  intro J K
  rfl

/-- Complete native NonUnitalAlgHom constructor readback. Multiplicativity
is the existing ambientEval_snd_mul theorem for the unchanged native X. -/
theorem evaluation_constructor (r : ℕ) (i : Fin r → X) :
  let hX := TruncatedPolynomialNilEvaluation.augmentation_square_zero_of_mul_zero A X hmul;
  let e₀ := TruncatedPolynomialNilEvaluation.ambientEval A (Fin r) X i 1 hX;
  TruncatedPolynomialNilEvaluation.evaluation A (Fin r) X i 1 hX =
    ({ toFun := fun z => (e₀ (z : TruncatedPolynomialNilAlgebra.quotient A (Fin r) 1)).snd
       map_zero' := by
         change (Unitization.sndHom A X) (e₀ 0) = 0
         rw [map_zero, map_zero]
       map_add' := by
         intro x y
         change (Unitization.sndHom A X) (e₀
           ((x : TruncatedPolynomialNilAlgebra.quotient A (Fin r) 1) +
             (y : TruncatedPolynomialNilAlgebra.quotient A (Fin r) 1))) = _
         simp only [map_add]
         rfl
       map_mul' := fun x y =>
         TruncatedPolynomialNilEvaluation.ambientEval_snd_mul A (Fin r) X i 1 hX x y
       map_smul' := by
         intro a z
         change (Unitization.sndHom A X) (e₀
           (a • (z : TruncatedPolynomialNilAlgebra.quotient A (Fin r) 1))) = _
         simp only [map_smul]
         rfl } : TruncatedPolynomialNilAlgebra.finiteObject A r 1 →ₙₐ[A] X) := by
  intro hX e₀
  ext z
  rfl

theorem evaluation_fields (r : ℕ) (i : Fin r → X) :
  let J : Ideal (MvPolynomial (Fin r) A) :=
    Ideal.span (Set.range (MvPolynomial.X : Fin r → MvPolynomial (Fin r) A));
  let K : Ideal (MvPolynomial (Fin r) A ⧸ J ^ 2) :=
    Ideal.map (Ideal.Quotient.mk (J ^ 2)) J;
  let e : K →ₙₐ[A] X :=
    TruncatedPolynomialNilEvaluation.evaluation A (Fin r) X i 1
      (TruncatedPolynomialNilEvaluation.augmentation_square_zero_of_mul_zero A X hmul);
  e 0 = 0 ∧
  (∀ x y : K, e (x + y) = e x + e y) ∧
  (∀ (a : A) (x : K), e (a • x) = a • e x) ∧
  (∀ x y : K, e (x * y) = e x * e y) := by
  intro J K e
  exact ⟨map_zero e, fun x y => map_add e x y,
    fun a x => map_smul e a x, fun x y => map_mul e x y⟩

end VasiuICM.FirstOrderCoordinateNativeBoundary

-- Future focused requests, not evidence of a compiler run.
set_option pp.universes true
set_option pp.explicit false
set_option pp.maxSteps 100000
set_option pp.proofs true
set_option pp.fullNames true
#check @VasiuICM.FirstOrderCoordinateNativeBoundary.original_type_1
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.original_type_1
#check @VasiuICM.FirstOrderCoordinateNativeBoundary.original_type_2
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.original_type_2
#check @VasiuICM.FirstOrderCoordinateNativeBoundary.original_type_3
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.original_type_3
#check @VasiuICM.FirstOrderCoordinateNativeBoundary.original_type_4
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.original_type_4
#check @VasiuICM.FirstOrderCoordinateNativeBoundary.original_type_5
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.original_type_5
#check @VasiuICM.FirstOrderCoordinateNativeBoundary.native_instances
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.native_instances
#check @VasiuICM.FirstOrderCoordinateNativeBoundary.native_bound_and_multiplication
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.native_bound_and_multiplication
#check @VasiuICM.FirstOrderCoordinateNativeBoundary.native_functor_object_carrier
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.native_functor_object_carrier
#check @VasiuICM.FirstOrderCoordinateNativeBoundary.native_chosen_cokernel_body
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.native_chosen_cokernel_body
#check @VasiuICM.FirstOrderCoordinateNativeBoundary.chosen_module_bodies
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.chosen_module_bodies
#check @VasiuICM.FirstOrderCoordinateNativeBoundary.chosen_module_instances
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.chosen_module_instances
#check @VasiuICM.FirstOrderCoordinateNativeBoundary.chosen_source_scalar_action
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.chosen_source_scalar_action
#check @VasiuICM.FirstOrderCoordinateNativeBoundary.chosen_alpha_body
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.chosen_alpha_body
#check @VasiuICM.FirstOrderCoordinateNativeBoundary.tensor_comparison_body
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.tensor_comparison_body
#check @VasiuICM.FirstOrderCoordinateNativeBoundary.prescribed_value_body
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.prescribed_value_body
#check @VasiuICM.FirstOrderCoordinateNativeBoundary.native_evaluation_map_body
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.native_evaluation_map_body
#check @VasiuICM.FirstOrderCoordinateNativeBoundary.evaluation_generator
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.evaluation_generator
#check @VasiuICM.FirstOrderCoordinateNativeBoundary.coordinate_equiv_body
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.coordinate_equiv_body
#check @VasiuICM.FirstOrderCoordinateNativeBoundary.tensor_donor_body
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.tensor_donor_body
#check @VasiuICM.FirstOrderCoordinateNativeBoundary.coordinate_equiv_constructor
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.coordinate_equiv_constructor
#check @VasiuICM.FirstOrderCoordinateNativeBoundary.coordinate_equiv_function_fields
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.coordinate_equiv_function_fields
#check @VasiuICM.FirstOrderCoordinateNativeBoundary.coordinate_equiv_inverse_laws_and_add
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.coordinate_equiv_inverse_laws_and_add
#check @VasiuICM.FirstOrderCoordinateNativeBoundary.inverse_coordinate_contraction
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.inverse_coordinate_contraction
#check @VasiuICM.FirstOrderCoordinateNativeBoundary.actual_function_left_inverse
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.actual_function_left_inverse
#check @VasiuICM.FirstOrderCoordinateNativeBoundary.actual_function_right_inverse
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.actual_function_right_inverse
#check @VasiuICM.FirstOrderCoordinateNativeBoundary.rank_zero_actual_bijective
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.rank_zero_actual_bijective
#check @VasiuICM.FirstOrderCoordinateNativeBoundary.finite_carrier
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.finite_carrier
#check @VasiuICM.FirstOrderCoordinateNativeBoundary.finite_instances
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.finite_instances
#check @VasiuICM.FirstOrderCoordinateNativeBoundary.evaluation_body
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.evaluation_body
#check @VasiuICM.FirstOrderCoordinateNativeBoundary.evaluation_constructor
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.evaluation_constructor
#check @VasiuICM.FirstOrderCoordinateNativeBoundary.evaluation_fields
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.evaluation_fields

#print VasiuICM.FirstOrderCoordinateNativeBoundary.typedCompositeLeftInv
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.typedCompositeLeftInv

#print VasiuICM.FirstOrderCoordinateNativeBoundary.typedCompositeRightInv
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.typedCompositeRightInv

#print VasiuICM.FirstOrderCoordinateNativeBoundary.typedCompositeAdd
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.typedCompositeAdd

#print VasiuICM.FirstOrderCoordinateNativeBoundary.typedCompositeConstructor
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.typedCompositeConstructor

#print VasiuICM.FirstOrderCoordinateNativeBoundary.typedCompositeFields
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.typedCompositeFields

#print VasiuICM.FirstOrderCoordinateNativeBoundary.inverseLawsFromReadbacks
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.inverseLawsFromReadbacks

#print VasiuICM.FirstOrderCoordinateNativeBoundary.typedCompositeFunction
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.typedCompositeFunction

#print VasiuICM.FirstOrderCoordinateNativeBoundary.typedCompositeEquiv
#print axioms VasiuICM.FirstOrderCoordinateNativeBoundary.typedCompositeEquiv
