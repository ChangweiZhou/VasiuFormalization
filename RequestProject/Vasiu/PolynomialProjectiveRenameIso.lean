import RequestProject.Vasiu.PolynomialProjectiveRenameGluing

/-! The glued maps are inverse by their literal affine ring inverses. -/
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ τ : Type v} (R : Type u) [CommRing R]

theorem polynomialProjectiveRename_hom_inv (e : σ ≃ τ) :
    polynomialProjectiveRename R e ≫ polynomialProjectiveRenameInverse R e = 𝟙 _ := by
  apply (polynomialProjectiveCoordinateOpenCover R σ).hom_ext
  intro j
  change Proj.awayι _ _ (MvPolynomial.isHomogeneous_X R j) one_pos ≫ _ =
    Proj.awayι _ _ (MvPolynomial.isHomogeneous_X R j) one_pos ≫ 𝟙 _
  rw [← Category.assoc,polynomialProjectiveRename_chart R e j]
  simp only [polynomialProjectiveRenameChart,Category.assoc,
    polynomialProjectiveRenameInverse_chart R e j,polynomialProjectiveRenameInverseChart]
  rw [← Category.assoc,← Spec.map_comp]
  have h : CommRingCat.ofHom (polynomialCoordinateRenameEquiv R e j).toRingHom ≫
      CommRingCat.ofHom (polynomialCoordinateRenameEquiv R e j).symm.toRingHom = 𝟙 _ := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    exact (polynomialCoordinateRenameEquiv R e j).symm_apply_apply z
  rw [h,Spec.map_id,Category.id_comp,Category.comp_id] <;> rfl

theorem polynomialProjectiveRename_inv_hom (e : σ ≃ τ) :
    polynomialProjectiveRenameInverse R e ≫ polynomialProjectiveRename R e = 𝟙 _ := by
  apply (polynomialProjectiveRenamedOpenCover R e).hom_ext
  intro j
  change Proj.awayι _ _ (MvPolynomial.isHomogeneous_X R (e j)) one_pos ≫ _ =
    Proj.awayι _ _ (MvPolynomial.isHomogeneous_X R (e j)) one_pos ≫ 𝟙 _
  rw [← Category.assoc]
  have hc := polynomialProjectiveRenameInverse_chart R e (j : σ)
  change (Proj.awayι _ _ (MvPolynomial.isHomogeneous_X R (e (j : σ))) one_pos ≫
    polynomialProjectiveRenameInverse R e) ≫ polynomialProjectiveRename R e = _
  exact (congrArg (fun f => f ≫ polynomialProjectiveRename R e) hc).trans (by
    simp only [polynomialProjectiveRenameInverseChart,Category.assoc,
      polynomialProjectiveRename_chart R e j,polynomialProjectiveRenameChart]
    rw [← Category.assoc,← Spec.map_comp]
    have h : CommRingCat.ofHom (polynomialCoordinateRenameEquiv R e j).symm.toRingHom ≫
        CommRingCat.ofHom (polynomialCoordinateRenameEquiv R e j).toRingHom = 𝟙 _ := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro z
      exact (polynomialCoordinateRenameEquiv R e j).apply_symm_apply z
    rw [h,Spec.map_id,Category.id_comp,Category.comp_id] <;> rfl)

def polynomialProjectiveRenameIso (e : σ ≃ τ) :
    Proj (MvPolynomial.homogeneousSubmodule σ R) ≅
      Proj (MvPolynomial.homogeneousSubmodule τ R) where
  hom := polynomialProjectiveRename R e
  inv := polynomialProjectiveRenameInverse R e
  hom_inv_id := polynomialProjectiveRename_hom_inv R e
  inv_hom_id := polynomialProjectiveRename_inv_hom R e

end VasiuICM
#print axioms VasiuICM.polynomialProjectiveRenameIso
