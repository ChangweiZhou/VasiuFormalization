import RequestProject.Reuse.TwoOpenPatchCoordinates
import RequestProject.Reuse.AwayLinearMapDenominator
import Mathlib.RingTheory.TensorProduct.Basic

noncomputable section
namespace VasiuICM
open TensorProduct
variable {A : Type*} [CommRing A] (x y : A)
local instance : Algebra (Localization.Away x) (Localization.Away (x*y)) := awayRightAlgebra x y
local instance : Algebra (Localization.Away y) (Localization.Away (x*y)) := awayLeftAlgebra x y
local instance : IsScalarTower A (Localization.Away x) (Localization.Away (x*y)) := awayRight_isScalarTower x y
local instance : IsScalarTower A (Localization.Away y) (Localization.Away (x*y)) := awayLeft_isScalarTower x y
variable (Px Py : Type*) [AddCommGroup Px] [AddCommGroup Py]
    [Module (Localization.Away x) Px] [Module (Localization.Away y) Py]

variable (e : (Localization.Away (x*y) ⊗[Localization.Away x] Px) ≃ₗ[Localization.Away (x*y)]
    (Localization.Away (x*y) ⊗[Localization.Away y] Py))


variable (n : ℕ) (j : Px →ₗ[Localization.Away x] (Fin n → Localization.Away x))

example [Module.FinitePresentation (Localization.Away y) Py] :
    ∃ (N : ℕ) (h : Py →ₗ[Localization.Away y] (Fin n → Localization.Away y)),
      ∀ v k,
        IsLocalization.Away.awayToAwayLeft
          (S := Localization.Away y) (P := Localization.Away (x*y)) y x (h v k) =
        algebraMap A (Localization.Away (x*y)) (x^N) *
          twoOpenPatchTransitionCoordinates x y Px Py e n j v k := twoOpenPatchCoordinates_denominator x y Px Py e n j
end VasiuICM
#print axioms VasiuICM.twoOpenPatchCoordinates_denominator
#print axioms VasiuICM.twoOpenPatchCoordinates_tmul
