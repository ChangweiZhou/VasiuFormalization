import RequestProject.Reuse.FirstOrderCoordinateProjections
/-! M1904 compiler-free native constructor, field, and readback consumers. -/
noncomputable section
namespace VasiuICM.TruncatedPolynomialNilAlgebra.ProjectionConsumer
universe uA uσ
variable (A : Type uA) [CommRing A] (σ : Type uσ) [DecidableEq σ]
attribute [local instance] NilpotentIdealAugmentation.idealScalarTower
  NilpotentIdealAugmentation.idealCommutingScalars
example : coordinateTarget A = Unitization A (VasiuSquareZeroModule.Carrier A) := rfl
example (i : σ) : MvPolynomial σ A →ₐ[A]
    Unitization A (VasiuSquareZeroModule.Carrier A) := coordinateEvaluation A σ i
example (i : σ) : (MvPolynomial σ A ⧸ (variableIdeal A σ) ^ 2) →ₐ[A]
    Unitization A (VasiuSquareZeroModule.Carrier A) := coordinateQuotientEvaluation A σ i
example (i : σ) : object A σ 1 →ₙₐ[A] VasiuSquareZeroModule.Carrier A :=
  coordinateProjection A σ i
example (i : σ) : object A σ 1 →ₙₐ[A] squareZeroModuleNilObject A A :=
  coordinateProjection A σ i
example (i : σ) (x : object A σ 1) :
    coordinateProjection A σ i x =
      (coordinateQuotientEvaluation A σ i (x : quotient A σ 1)).snd := rfl
example (i : σ) (x y : object A σ 1) :
    coordinateProjection A σ i (x * y) =
      coordinateProjection A σ i x * coordinateProjection A σ i y :=
  map_mul (coordinateProjection A σ i) x y
example (i : σ) (a : A) (x : object A σ 1) :
    coordinateProjection A σ i (a • x) = a • coordinateProjection A σ i x :=
  map_smul (coordinateProjection A σ i) a x
example (i : σ) (p : polynomial A σ) :
    coordinateQuotientEvaluation A σ i
      (Ideal.Quotient.mk ((variableIdeal A σ) ^ 2) p) = coordinateEvaluation A σ i p :=
  coordinateQuotientEvaluation_mk A σ i p
example (i : σ) (x : object A σ 1) :
    (coordinateQuotientEvaluation A σ i (x : quotient A σ 1)).fst = 0 :=
  coordinateQuotientEvaluation_fst A σ i x
example (i j : σ) : coordinateProjection A σ i (generator A σ j) =
    VasiuSquareZeroModule.ofModule A (if i = j then 1 else 0) :=
  coordinateProjection_generator A σ i j
example (i j : σ) (a : A) :
    coordinateProjection A σ i
      (coordinateInclusion A σ j (VasiuSquareZeroModule.ofModule A a)) =
      a • VasiuSquareZeroModule.ofModule A (if i = j then 1 else 0) :=
  coordinateProjection_coordinateInclusion A σ i j a
example (i : σ) : coordinateProjection A σ i (generator A σ i) =
    VasiuSquareZeroModule.ofModule A 1 := by
  rw [coordinateProjection_generator, if_pos rfl]
example (i j : σ) (h : i ≠ j) : coordinateProjection A σ i (generator A σ j) =
    VasiuSquareZeroModule.ofModule A 0 := by
  rw [coordinateProjection_generator, if_neg h]
example (i : σ) : coordinateProjection A σ i =
    ({ toFun := fun x => (coordinateQuotientEvaluation A σ i
          (x : quotient A σ 1)).snd
       map_zero' := (coordinateProjection A σ i).map_zero
       map_add' := (coordinateProjection A σ i).map_add
       map_mul' := (coordinateProjection A σ i).map_mul
       map_smul' := (coordinateProjection A σ i).map_smul } :
      object A σ 1 →ₙₐ[A] VasiuSquareZeroModule.Carrier A) := by
  ext x
  rfl
end VasiuICM.TruncatedPolynomialNilAlgebra.ProjectionConsumer
