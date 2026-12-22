import RequestProject.Vasiu.FilteredCubicAffineBaseChange
import RequestProject.Vasiu.LocalizedPointedCubicModelPayload

/-! Actual pointed cubic model preservation under arbitrary affine-scheme
base change. The coefficients are mapped by the literal appTop ring map. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
attribute [local instance] MvPolynomial.gradedAlgebra

theorem pointedCubicModel_affine_baseChange
    {S T : Scheme.{u}} [IsAffine S] [IsAffine T]
    (A : AbelianSchemeCore S) (k : T ⟶ S)
    (hmodel : HasPointedHomogeneousFilteredCubicModel A) :
    HasPointedHomogeneousFilteredCubicModel (A.baseChange k) := by
  obtain ⟨a1,a2,a3,a4,a6,φ,hiso,hover,hpoint⟩ := hmodel
  letI : IsIso φ := hiso
  let p := homogeneousCubicSchemeι _
    (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) ≫ threeProjectiveSpaceOverAffine S
  let F : (A.baseChange k).carrier ≅ pullback p k :=
    asIso (pullback.map A.hom k p k φ (𝟙 _) (𝟙 _)
      (by simpa only [Category.comp_id] using! hover.symm) (by simp))
  let E := filteredCubicAffineBaseChangeIso k a1 a2 a3 a4 a6
  have hFfst : F.hom ≫ pullback.fst p k = pullback.fst A.hom k ≫ φ := by
    simp [F,pullback.map]
  have hFsnd : F.hom ≫ pullback.snd p k = (A.baseChange k).hom := by
    simp [F,pullback.map,baseChange_hom]
  refine ⟨k.appTop a1,k.appTop a2,k.appTop a3,k.appTop a4,k.appTop a6,
    F.hom ≫ E.inv,inferInstance,?_,?_⟩
  · rw [Category.assoc,← filteredCubicAffineBaseChangeIso_hom_snd k a1 a2 a3 a4 a6]
    change F.hom ≫ E.inv ≫ E.hom ≫ pullback.snd p k = _
    rw [Iso.inv_hom_id_assoc]
    exact hFsnd
  · apply (cancel_mono E.hom).mp
    rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
    change (A.baseChange k).one ≫ F.hom =
      filteredCubicInfinity T (k.appTop a1) (k.appTop a2) (k.appTop a3)
        (k.appTop a4) (k.appTop a6) ≫ E.hom
    rw [filteredCubicAffineBaseChangeIso_infinity]
    apply pullback.hom_ext
    · rw [Category.assoc,hFfst,← Category.assoc,A.baseChange_one_comp_fst,
        Category.assoc,hpoint,pullback.lift_fst]
    · rw [Category.assoc,hFsnd,pullback.lift_snd]
      exact (A.baseChange k).one_hom

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.pointedCubicModel_affine_baseChange
