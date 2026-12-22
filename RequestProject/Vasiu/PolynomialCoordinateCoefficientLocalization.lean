import RequestProject.Reuse.HomogeneousLocalizationMapCompat
import RequestProject.Vasiu.PolynomialCoordinateOverlapRatios
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Literal homogeneous-localization coefficient maps on normalized charts
and their same product-coordinate overlap, retaining nilpotents. -/
noncomputable section
universe u v w
open HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
  {σ : Type w} (ρ : R →+* S)

def polynomialCoordinateCoefficientMap (i : σ) :
    Away (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i) →+*
      Away (MvPolynomial.homogeneousSubmodule σ S) (MvPolynomial.X i) :=
  HomogeneousLocalization.mapV428
    (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.homogeneousSubmodule σ S)
    (MvPolynomial.map ρ) (by
      rintro a ⟨n,rfl⟩
      exact ⟨n,by simp only [map_pow,MvPolynomial.map_X]⟩)
    (fun _ _ ha => ha.map ρ)

def polynomialCoordinateOverlapCoefficientMap (i j : σ) :
    Away (MvPolynomial.homogeneousSubmodule σ R)
      ((MvPolynomial.X i : MvPolynomial σ R)*MvPolynomial.X j) →+*
    Away (MvPolynomial.homogeneousSubmodule σ S)
      ((MvPolynomial.X i : MvPolynomial σ S)*MvPolynomial.X j) :=
  HomogeneousLocalization.mapV428
    (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.homogeneousSubmodule σ S)
    (MvPolynomial.map ρ) (by
      rintro a ⟨n,rfl⟩
      exact ⟨n,by simp only [map_pow,map_mul,MvPolynomial.map_X]⟩)
    (fun _ _ ha => ha.map ρ)

theorem polynomialCoordinateCoefficientMap_mk (i : σ) (n : ℕ)
    (a : MvPolynomial σ R) (ha : a ∈ MvPolynomial.homogeneousSubmodule σ R (n • 1)) :
    polynomialCoordinateCoefficientMap ρ i
      (Away.mk _ (MvPolynomial.isHomogeneous_X R i) n a ha) =
    Away.mk _ (MvPolynomial.isHomogeneous_X S i) n (MvPolynomial.map ρ a) (ha.map ρ) := by
  unfold polynomialCoordinateCoefficientMap Away.mk
  rw [HomogeneousLocalization.mapV428, HomogeneousLocalization.map_mk]
  apply congrArg HomogeneousLocalization.mk
  apply HomogeneousLocalization.NumDenSameDeg.ext
  · rfl
  · rfl
  · change MvPolynomial.map ρ ((MvPolynomial.X i)^n) = (MvPolynomial.X i)^n
    simp only [map_pow,MvPolynomial.map_X]

theorem polynomialCoordinateOverlapCoefficientMap_mk (i j : σ) (n : ℕ)
    (a : MvPolynomial σ R) (ha : a ∈ MvPolynomial.homogeneousSubmodule σ R (n • (1+1))) :
    polynomialCoordinateOverlapCoefficientMap ρ i j
      (Away.mk _ (SetLike.mul_mem_graded (MvPolynomial.isHomogeneous_X R i)
        (MvPolynomial.isHomogeneous_X R j)) n a ha) =
    Away.mk _ (SetLike.mul_mem_graded (MvPolynomial.isHomogeneous_X S i)
      (MvPolynomial.isHomogeneous_X S j)) n (MvPolynomial.map ρ a) (ha.map ρ) := by
  unfold polynomialCoordinateOverlapCoefficientMap Away.mk
  rw [HomogeneousLocalization.mapV428, HomogeneousLocalization.map_mk]
  apply congrArg HomogeneousLocalization.mk
  apply HomogeneousLocalization.NumDenSameDeg.ext
  · rfl
  · rfl
  · change MvPolynomial.map ρ ((MvPolynomial.X i*MvPolynomial.X j)^n) =
      (MvPolynomial.X i*MvPolynomial.X j)^n
    simp only [map_pow,map_mul,MvPolynomial.map_X]

theorem polynomialCoordinateCoefficientMap_overlap_left (i j : σ)
    (z : Away (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i)) :
    polynomialCoordinateOverlapCoefficientMap ρ i j
      (polynomialCoordinateOverlapLeft (R := R) i j z) =
    polynomialCoordinateOverlapLeft (R := S) i j (polynomialCoordinateCoefficientMap ρ i z) := by
  obtain ⟨n,a,ha,rfl⟩ := Away.mk_surjective _ (MvPolynomial.isHomogeneous_X R i) z
  unfold polynomialCoordinateOverlapLeft
  rw [awayMap_mk,polynomialCoordinateOverlapCoefficientMap_mk,
    polynomialCoordinateCoefficientMap_mk,awayMap_mk]
  simp only [map_mul,map_pow,MvPolynomial.map_X]

theorem polynomialCoordinateCoefficientMap_overlap_right (i j : σ)
    (z : Away (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X j)) :
    polynomialCoordinateOverlapCoefficientMap ρ i j
      (polynomialCoordinateOverlapRight (R := R) i j z) =
    polynomialCoordinateOverlapRight (R := S) i j (polynomialCoordinateCoefficientMap ρ j z) := by
  obtain ⟨n,a,ha,rfl⟩ := Away.mk_surjective _ (MvPolynomial.isHomogeneous_X R j) z
  unfold polynomialCoordinateOverlapRight
  rw [awayMap_mk,polynomialCoordinateOverlapCoefficientMap_mk,
    polynomialCoordinateCoefficientMap_mk,awayMap_mk]
  simp only [map_mul,map_pow,MvPolynomial.map_X]

end VasiuICM
#print axioms VasiuICM.polynomialCoordinateCoefficientMap_mk
#print axioms VasiuICM.polynomialCoordinateOverlapCoefficientMap_mk
#print axioms VasiuICM.polynomialCoordinateCoefficientMap_overlap_left
#print axioms VasiuICM.polynomialCoordinateCoefficientMap_overlap_right
