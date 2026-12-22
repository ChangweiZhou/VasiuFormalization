import RequestProject.Reuse.DoubleAwayCanonical
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.BaseChange

noncomputable section
namespace VasiuICM
variable {A : Type*} [CommRing A] (x y : A)

theorem doubleAwayLeft_isLocalization :
    letI := awayLeftAlgebra x y
    IsLocalization.Away (algebraMap A (Localization.Away y) x)
      (Localization.Away (x*y)) := by
  letI := awayLeftAlgebra x y
  exact IsLocalization.isLocalization_of_algEquiv _ (doubleAwayLeftEquiv x y)

theorem doubleAwayRight_isLocalization :
    letI := awayRightAlgebra x y
    IsLocalization.Away (algebraMap A (Localization.Away x) y)
      (Localization.Away (x*y)) := by
  letI := awayRightAlgebra x y
  exact IsLocalization.isLocalization_of_algEquiv _ (doubleAwayRightEquiv x y)

theorem awayLeft_isScalarTower :
    letI := awayLeftAlgebra x y
    IsScalarTower A (Localization.Away y) (Localization.Away (x*y)) := by
  letI := awayLeftAlgebra x y
  exact IsScalarTower.of_algebraMap_eq fun a =>
    (IsLocalization.Away.awayToAwayLeft_eq y x a).symm

theorem awayRight_isScalarTower :
    letI := awayRightAlgebra x y
    IsScalarTower A (Localization.Away x) (Localization.Away (x*y)) := by
  letI := awayRightAlgebra x y
  exact IsScalarTower.of_algebraMap_eq fun a =>
    (IsLocalization.Away.awayToAwayRight_eq x y a).symm

theorem awayLeft_injective (hx : IsSMulRegular A x) :
    Function.Injective (IsLocalization.Away.awayToAwayLeft
      (S := Localization.Away y) (P := Localization.Away (x*y)) y x) := by
  letI := awayLeftAlgebra x y
  letI := doubleAwayLeft_isLocalization x y
  have hr := hx.of_isLocalization (Localization.Away y) (Submonoid.powers y)
  apply (IsLocalizedModule.injective_iff_isRegular
    (Submonoid.powers (algebraMap A (Localization.Away y) x))
    (Algebra.linearMap (Localization.Away y) (Localization.Away (x*y)))).mpr
  intro c
  obtain ⟨n, hn⟩ := c.property
  change IsSMulRegular (Localization.Away y) (c : Localization.Away y)
  rw [← hn]
  exact hr.pow n

theorem awayLeft_tensor_injective
    (hx : IsSMulRegular A x) (P : Type*) [AddCommGroup P]
    [Module (Localization.Away y) P] [Module.Projective (Localization.Away y) P] :
    letI := awayLeftAlgebra x y
    Function.Injective (TensorProduct.mk (Localization.Away y)
      (Localization.Away (x*y)) P 1) := by
  letI := awayLeftAlgebra x y
  have hj : Function.Injective
      (Algebra.linearMap (Localization.Away y) (Localization.Away (x*y))) :=
    awayLeft_injective x y hx
  have ht := Module.Flat.rTensor_preserves_injective_linearMap (M := P)
    (Algebra.linearMap (Localization.Away y) (Localization.Away (x*y))) hj
  intro u v huv
  apply (TensorProduct.lid (Localization.Away y) P).symm.injective
  apply ht
  simpa using! huv

end VasiuICM
#print axioms VasiuICM.awayLeft_injective
#print axioms VasiuICM.awayLeft_tensor_injective
#print axioms VasiuICM.doubleAwayLeft_isLocalization
#print axioms VasiuICM.doubleAwayRight_isLocalization
