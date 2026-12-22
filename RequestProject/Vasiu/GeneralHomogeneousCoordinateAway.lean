import RequestProject.Vasiu.HomogeneousCoordinateRescaling
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.Localization.Away.Basic

/-! Actual homogeneous coordinate charts for arbitrary variable sets.
These are the structural constants, literal ratios, and native localization
 evaluation, with no chart-isomorphism premise. -/
noncomputable section
universe u v
open HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Actual structural constants in the degree-zero chart. -/
def generalHomogeneousCoordinateAwayConstants {σ : Type u} {R : Type u} [CommRing R] (j : σ) :
    R →+* Away (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X j) :=
  (fromZeroRingHom (MvPolynomial.homogeneousSubmodule σ R) _).comp
    (algebraMap R (MvPolynomial.homogeneousSubmodule σ R 0))

def generalHomogeneousCoordinateAwayRatio {σ : Type u} {R : Type u} [CommRing R] (j i : σ) :
    Away (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X j) :=
  Away.mk _ (MvPolynomial.isHomogeneous_X R j) 1 (MvPolynomial.X i)
    (by simpa only [smul_eq_mul,mul_one] using! MvPolynomial.isHomogeneous_X R i)

theorem generalHomogeneousCoordinateAwayRatio_self {σ : Type u} {R : Type u} [CommRing R] (j : σ) :
    generalHomogeneousCoordinateAwayRatio (R := R) j j = 1 := by
  apply HomogeneousLocalization.val_injective _
  simp only [generalHomogeneousCoordinateAwayRatio,Away.val_mk,pow_one,val_one]
  exact Localization.mk_self (⟨MvPolynomial.X j,⟨1,by simp⟩⟩ :
    Submonoid.powers (MvPolynomial.X j : MvPolynomial σ R))


/-- Actual degree-zero localization evaluation, obtained by restricting the
native Away.lift of polynomial evaluation to HomogeneousLocalization.Away. -/
def generalHomogeneousCoordinateAwayEvaluation
    {σ : Type u} {R : Type u} {C : Type v} [CommRing R] [CommRing C]
    (ρ : R →+* C) (a : σ → C) (j : σ) (ha : IsUnit (a j)) :
    Away (MvPolynomial.homogeneousSubmodule σ R)
      (MvPolynomial.X j) →+* C :=
  (IsLocalization.Away.lift (S := Localization.Away (MvPolynomial.X j : MvPolynomial σ R))
    (g := MvPolynomial.eval₂Hom ρ a) (MvPolynomial.X j)
    (by simpa only [MvPolynomial.eval₂Hom_X'] using! ha)).comp
      (algebraMap _ (Localization.Away (MvPolynomial.X j : MvPolynomial σ R)))

/-- The actual evaluated homogeneous fraction satisfies the denominator
identity. This avoids imposing a field or choosing inverses in C. -/
theorem generalHomogeneousCoordinateAwayEvaluation_mk_spec
    {σ : Type u} {R : Type u} {C : Type v} [CommRing R] [CommRing C]
    (ρ : R →+* C) (a : σ → C) (j : σ) (ha : IsUnit (a j))
    (k : ℕ) (p : MvPolynomial σ R)
    (hp : p ∈ MvPolynomial.homogeneousSubmodule σ R (k • (1 : ℕ))) :
    (a j)^k * generalHomogeneousCoordinateAwayEvaluation ρ a j ha
      (Away.mk (MvPolynomial.homogeneousSubmodule σ R)
        (MvPolynomial.isHomogeneous_X R j) k p hp) =
      MvPolynomial.eval₂Hom ρ a p := by
  let L := IsLocalization.Away.lift
    (S := Localization.Away (MvPolynomial.X j : MvPolynomial σ R))
    (g := MvPolynomial.eval₂Hom ρ a) (MvPolynomial.X j)
    (show IsUnit (MvPolynomial.eval₂Hom ρ a (MvPolynomial.X j)) by
      simpa only [MvPolynomial.eval₂Hom_X'] using! ha)
  have h := congrArg L (IsLocalization.mk'_spec'
    (Localization.Away (MvPolynomial.X j : MvPolynomial σ R)) p
    (⟨(MvPolynomial.X j)^k,⟨k,rfl⟩⟩ : Submonoid.powers (MvPolynomial.X j)))
  change (a j)^k * L ((Away.mk (MvPolynomial.homogeneousSubmodule σ R)
    (MvPolynomial.isHomogeneous_X R j) k p hp).val) = _
  rw [Away.val_mk,Localization.mk_eq_mk']
  simpa only [L,map_mul,IsLocalization.Away.lift_eq,map_pow,MvPolynomial.eval₂Hom_X'] using! h


end VasiuICM
#print axioms VasiuICM.generalHomogeneousCoordinateAwayEvaluation_mk_spec
