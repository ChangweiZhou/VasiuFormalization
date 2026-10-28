import RequestProject.Vasiu.PolynomialCoordinateRenameFractionReadback
import RequestProject.Vasiu.PolynomialCoordinateOverlapRatios

/-! Actual fixed-denominator overlap renaming and SAME chart restriction
squares, including the inverse square used by contravariant Spec. -/
noncomputable section
universe u v w
open HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type v} {τ : Type w} (R : Type u) [CommRing R]

theorem polynomialCoordinateOverlapRename_left (e : σ ≃ τ) (i j : σ)
    (z : Away (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i)) :
    polynomialCoordinateOverlapRenameEquiv R e i j
      (polynomialCoordinateOverlapLeft (R := R) i j z) =
    polynomialCoordinateOverlapLeft (R := R) (e i) (e j) (polynomialCoordinateRenameEquiv R e i z) := by
  obtain ⟨k,a,ha,rfl⟩ := Away.mk_surjective _ (MvPolynomial.isHomogeneous_X R i) z
  unfold polynomialCoordinateOverlapLeft
  rw [awayMap_mk,polynomialCoordinateOverlapRenameEquiv_mk,
    polynomialCoordinateRenameEquiv_mk,awayMap_mk]
  simp only [map_mul,map_pow,MvPolynomial.rename_X]

theorem polynomialCoordinateOverlapRename_left_symm (e : σ ≃ τ) (i j : σ)
    (z : Away (MvPolynomial.homogeneousSubmodule τ R) (MvPolynomial.X (e i))) :
    (polynomialCoordinateOverlapRenameEquiv R e i j).symm
      (polynomialCoordinateOverlapLeft (R := R) (e i) (e j) z) =
    polynomialCoordinateOverlapLeft (R := R) i j ((polynomialCoordinateRenameEquiv R e i).symm z) := by
  apply (polynomialCoordinateOverlapRenameEquiv R e i j).injective
  rw [RingEquiv.apply_symm_apply,polynomialCoordinateOverlapRename_left,RingEquiv.apply_symm_apply]

theorem polynomialCoordinateOverlapRename_right (e : σ ≃ τ) (i j : σ)
    (z : Away (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X j)) :
    polynomialCoordinateOverlapRenameEquiv R e i j
      (polynomialCoordinateOverlapRight (R := R) i j z) =
    polynomialCoordinateOverlapRight (R := R) (e i) (e j) (polynomialCoordinateRenameEquiv R e j z) := by
  obtain ⟨k,a,ha,rfl⟩ := Away.mk_surjective _ (MvPolynomial.isHomogeneous_X R j) z
  unfold polynomialCoordinateOverlapRight
  rw [awayMap_mk,polynomialCoordinateOverlapRenameEquiv_mk,
    polynomialCoordinateRenameEquiv_mk,awayMap_mk]
  simp only [map_mul,map_pow,MvPolynomial.rename_X]

theorem polynomialCoordinateOverlapRename_right_symm (e : σ ≃ τ) (i j : σ)
    (z : Away (MvPolynomial.homogeneousSubmodule τ R) (MvPolynomial.X (e j))) :
    (polynomialCoordinateOverlapRenameEquiv R e i j).symm
      (polynomialCoordinateOverlapRight (R := R) (e i) (e j) z) =
    polynomialCoordinateOverlapRight (R := R) i j ((polynomialCoordinateRenameEquiv R e j).symm z) := by
  apply (polynomialCoordinateOverlapRenameEquiv R e i j).injective
  rw [RingEquiv.apply_symm_apply,polynomialCoordinateOverlapRename_right,RingEquiv.apply_symm_apply]

end VasiuICM
#print axioms VasiuICM.polynomialCoordinateOverlapRename_left_symm
#print axioms VasiuICM.polynomialCoordinateOverlapRename_right_symm
