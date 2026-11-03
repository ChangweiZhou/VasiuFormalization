import RequestProject.Reuse.DoubleAwayLeftInjection
open VasiuICM
example {A : Type*} [CommRing A] (x y : A) (hx : IsSMulRegular A x) :
    Function.Injective (IsLocalization.Away.awayToAwayLeft
      (S := Localization.Away y) (P := Localization.Away (x*y)) y x) :=
  awayLeft_injective x y hx
example {A : Type*} [CommRing A] (x y : A) (hx : IsSMulRegular A x)
    (P : Type*) [AddCommGroup P] [Module (Localization.Away y) P]
    [Module.Projective (Localization.Away y) P] :
    letI := awayLeftAlgebra x y
    Function.Injective (TensorProduct.mk (Localization.Away y)
      (Localization.Away (x*y)) P 1) := awayLeft_tensor_injective x y hx P
#print axioms awayLeft_tensor_injective
#print axioms awayLeft_injective
#print axioms doubleAwayLeft_isLocalization
#print axioms doubleAwayRight_isLocalization
#print axioms awayLeft_isScalarTower
#print axioms awayRight_isScalarTower
