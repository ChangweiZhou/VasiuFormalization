import RequestProject.Reuse.TwoOpenPatchModule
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

/-- Base-changed coordinates of the x-chart, with no choice of free chart. -/
def twoOpenPatchCoordinates :
    (Localization.Away (x*y) ⊗[Localization.Away x] Px) →ₗ[Localization.Away (x*y)]
      (Fin n → Localization.Away (x*y)) :=
  LinearMap.pi fun k =>
    ((Algebra.linearMap (Localization.Away x) (Localization.Away (x*y))).comp
      ((LinearMap.proj k).comp j)).liftBaseChange (Localization.Away (x*y))

theorem twoOpenPatchCoordinates_tmul (u : Px) (k : Fin n) :
    twoOpenPatchCoordinates x y Px n j (1 ⊗ₜ[Localization.Away x] u) k =
      IsLocalization.Away.awayToAwayRight
        (S := Localization.Away x) (P := Localization.Away (x*y)) x y (j u k) := by
  simp [twoOpenPatchCoordinates]
  rfl

/-- Actual transition coordinates viewed linearly over the y-chart. -/
def twoOpenPatchTransitionCoordinates :
    Py →ₗ[Localization.Away y] (Fin n → Localization.Away (x*y)) :=
  (((twoOpenPatchCoordinates x y Px n j).comp e.symm.toLinearMap).restrictScalars
    (Localization.Away y)).comp
      (TensorProduct.mk (Localization.Away y) (Localization.Away (x*y)) Py 1)

/-- Derive a common denominator over Ay, never assume Py finite over A. -/
theorem twoOpenPatchCoordinates_denominator [Module.FinitePresentation (Localization.Away y) Py] :
    ∃ (N : ℕ) (h : Py →ₗ[Localization.Away y] (Fin n → Localization.Away y)),
      ∀ v k,
        IsLocalization.Away.awayToAwayLeft
          (S := Localization.Away y) (P := Localization.Away (x*y)) y x (h v k) =
        algebraMap A (Localization.Away (x*y)) (x^N) *
          twoOpenPatchTransitionCoordinates x y Px Py e n j v k := by
  let g : Py →ₗ[Localization.Away y]
      (Fin n → Localization.Away (algebraMap A (Localization.Away y) x)) :=
    LinearMap.pi fun k => (doubleAwayLeftEquiv x y).symm.toLinearMap.comp
      ((LinearMap.proj k).comp (twoOpenPatchTransitionCoordinates x y Px Py e n j))
  obtain ⟨N,h,hh⟩ := away_linearMap_common_denominator
    (algebraMap A (Localization.Away y) x) n g
  refine ⟨N,h,?_⟩
  intro v k
  have he := congrArg (doubleAwayLeftEquiv x y) (hh v k)
  simp only [map_mul, AlgEquiv.commutes, g, LinearMap.pi_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, AlgEquiv.toLinearMap_apply,
    AlgEquiv.apply_symm_apply, ← map_pow] at he
  change IsLocalization.Away.awayToAwayLeft
      (S := Localization.Away y) (P := Localization.Away (x*y)) y x (h v k) =
    IsLocalization.Away.awayToAwayLeft
      (S := Localization.Away y) (P := Localization.Away (x*y)) y x
      (algebraMap A (Localization.Away y) (x^N)) *
      twoOpenPatchTransitionCoordinates x y Px Py e n j v k at he
  rw [IsLocalization.Away.awayToAwayLeft_eq] at he
  exact he

end VasiuICM
#print axioms VasiuICM.twoOpenPatchCoordinates_denominator
#print axioms VasiuICM.twoOpenPatchCoordinates_tmul
