import RequestProject.Reuse.FirstOrderCoordinateInclusions
/-! Full native source/target constructors, fields, and operation readbacks. -/
noncomputable section
namespace VasiuICM.TruncatedPolynomialNilAlgebra.Consumer
universe uA uσ
variable (A : Type uA) [CommRing A] (σ : Type uσ)
attribute [local instance] NilpotentIdealAugmentation.idealScalarTower
  NilpotentIdealAugmentation.idealCommutingScalars

example : variableIdeal A σ = Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A)) := rfl
example : quotient A σ 1 = (MvPolynomial σ A ⧸ (variableIdeal A σ) ^ (1 + 1)) := rfl
example : imageIdeal A σ 1 =
    Ideal.map (Ideal.Quotient.mk ((variableIdeal A σ) ^ (1 + 1))) (variableIdeal A σ) := rfl
example : object A σ 1 =
    NilpotentIdealAugmentation.ofPositivePowEqBot A (quotient A σ 1) (imageIdeal A σ 1)
      (1 + 1) (Nat.zero_lt_succ 1) (imageIdeal_pow_eq_bot A σ 1) := rfl
example : (object A σ 1).carrier = imageIdeal A σ 1 := rfl
example : (object A σ 1).ringStructure =
    (inferInstance : NonUnitalCommRing (imageIdeal A σ 1)) := rfl
example : (object A σ 1).moduleStructure =
    (inferInstance : Module A (imageIdeal A σ 1)) := rfl
example : (object A σ 1).scalarTower =
    NilpotentIdealAugmentation.idealScalarTower A (quotient A σ 1) (imageIdeal A σ 1) := rfl
example : (object A σ 1).commutingScalars =
    NilpotentIdealAugmentation.idealCommutingScalars A (quotient A σ 1) (imageIdeal A σ 1) := rfl
example : (object A σ 1).nilpotent =
    ⟨1 + 1, NilpotentIdealAugmentation.augmentation_pow_eq_bot A
      (quotient A σ 1) (imageIdeal A σ 1) (1 + 1) (Nat.zero_lt_succ 1)
      (imageIdeal_pow_eq_bot A σ 1)⟩ := rfl

example : squareZeroModuleNilObject A A = AugmentationNilAlgebra.of A
    (VasiuSquareZeroModule.Carrier A) ⟨2, VasiuSquareZeroModule.augmentation_square_zero A A⟩ := rfl
example : (squareZeroModuleNilObject A A).carrier = VasiuSquareZeroModule.Carrier A := rfl
example : (squareZeroModuleNilObject A A).ringStructure =
    VasiuSquareZeroModule.carrierNonUnitalCommRing A := rfl
example : (squareZeroModuleNilObject A A).moduleStructure =
    VasiuSquareZeroModule.carrierModule A A := rfl
example : (squareZeroModuleNilObject A A).scalarTower =
    VasiuSquareZeroModule.carrierTower A A := rfl
example : (squareZeroModuleNilObject A A).commutingScalars =
    VasiuSquareZeroModule.carrierSMulComm A A := rfl
example : (squareZeroModuleNilObject A A).nilpotent =
    ⟨2, VasiuSquareZeroModule.augmentation_square_zero A A⟩ := rfl
example (a b : squareZeroModuleNilObject A A) : a * b = 0 := rfl
example (a b : A) : (VasiuSquareZeroModule.ofModule A (a + b)) =
    VasiuSquareZeroModule.ofModule A a + VasiuSquareZeroModule.ofModule A b := rfl
example (a b : A) : VasiuSquareZeroModule.ofModule A (a * b) =
    a • VasiuSquareZeroModule.ofModule A b := rfl

example (x y : object A σ 1) :
    ((x * y : object A σ 1) : quotient A σ 1) = (x : quotient A σ 1) * (y : quotient A σ 1) := rfl
example (x y : object A σ 1) :
    ((x + y : object A σ 1) : quotient A σ 1) = (x : quotient A σ 1) + (y : quotient A σ 1) := rfl
example (a : A) (x : object A σ 1) :
    ((a • x : object A σ 1) : quotient A σ 1) = a • (x : quotient A σ 1) := rfl
example (i : σ) : (variableRepresentative A σ i : polynomial A σ) = MvPolynomial.X i := rfl
example (i : σ) : generator A σ i = mkIdeal A σ 1 (variableRepresentative A σ i) := rfl
example (i : σ) : ((generator A σ i) : quotient A σ 1) =
    Ideal.Quotient.mk ((variableIdeal A σ) ^ (1 + 1)) (MvPolynomial.X i) := generator_coe A σ i
example (x y : object A σ 1) : x * y = 0 := firstOrder_mul_zero A σ x y

example (i : σ) : VasiuSquareZeroModule.Carrier A →ₙₐ[A] imageIdeal A σ 1 := coordinateInclusion A σ i
example (i : σ) : (coordinateInclusion A σ i).toFun =
    fun a => VasiuSquareZeroModule.linearEquiv A A a • generator A σ i := rfl
example (i : σ) : coordinateInclusion A σ i =
    { toFun := fun a => VasiuSquareZeroModule.linearEquiv A A a • generator A σ i
      map_zero' := (coordinateInclusion A σ i).map_zero'
      map_add' := (coordinateInclusion A σ i).map_add'
      map_mul' := (coordinateInclusion A σ i).map_mul'
      map_smul' := (coordinateInclusion A σ i).map_smul' } := rfl
example (i : σ) (a : A) : coordinateInclusion A σ i (VasiuSquareZeroModule.ofModule A a) =
    a • generator A σ i := coordinateInclusion_ofModule A σ i a
example (i : σ) : coordinateInclusion A σ i (VasiuSquareZeroModule.ofModule A 1) =
    generator A σ i := coordinateInclusion_one A σ i
example (i : σ) (a : A) :
    ((coordinateInclusion A σ i (VasiuSquareZeroModule.ofModule A a)) : quotient A σ 1) =
    a • Ideal.Quotient.mk ((variableIdeal A σ) ^ (1 + 1)) (MvPolynomial.X i) := coordinateInclusion_coe A σ i a
example (i : σ) : coordinateInclusion A σ i 0 = 0 := coordinateInclusion_zero A σ i
example (i : σ) (a b : squareZeroModuleNilObject A A) :
    coordinateInclusion A σ i (a + b) = coordinateInclusion A σ i a + coordinateInclusion A σ i b :=
  coordinateInclusion_add A σ i a b
example (i : σ) (a : A) (b : squareZeroModuleNilObject A A) :
    coordinateInclusion A σ i (a • b) = a • coordinateInclusion A σ i b := coordinateInclusion_smul A σ i a b
example (i : σ) (a b : squareZeroModuleNilObject A A) :
    coordinateInclusion A σ i (a * b) = coordinateInclusion A σ i a * coordinateInclusion A σ i b :=
  coordinateInclusion_mul A σ i a b
end VasiuICM.TruncatedPolynomialNilAlgebra.Consumer
