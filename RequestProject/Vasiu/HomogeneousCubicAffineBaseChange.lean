import RequestProject.Vasiu.HomogeneousCubicScalarBaseChange

/-! Scalar base change over the actual affine schemes S and T. Coefficients
are transported by the literal k.appTop.hom; native isoSpec naturality
identifies the base square. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {S T : Scheme.{u}} [IsAffine S] [IsAffine T] (k : T ⟶ S)
    (F : MvPolynomial (Fin 3) Γ(S,⊤)) (hF : F.IsHomogeneous 3)

theorem homogeneousCubicCoefficientMap_affine_isPullback :
    IsPullback (homogeneousCubicCoefficientMap k.appTop.hom F hF)
      (homogeneousCubicSchemeι (MvPolynomial.map k.appTop.hom F) (hF.map _) ≫
        threeProjectiveSpaceOverAffine T)
      (homogeneousCubicSchemeι F hF ≫ threeProjectiveSpaceOverAffine S) k := by
  letI : Algebra Γ(S,⊤) Γ(T,⊤) := k.appTop.hom.toAlgebra
  have H := homogeneousCubicCoefficientMap_isPullback Γ(T,⊤) F hF
  refine H.of_iso (Iso.refl _) (Iso.refl _) T.isoSpec.symm S.isoSpec.symm ?_ ?_ ?_ ?_
  · simp
    rfl
  · simp only [Iso.refl_hom,Iso.symm_hom,Category.id_comp,
      homogeneousCubicSchemeToSpec,threeProjectiveSpaceOverAffine,Category.assoc]
    rfl
  · simp only [Iso.refl_hom,Iso.symm_hom,Category.id_comp,
      homogeneousCubicSchemeToSpec,threeProjectiveSpaceOverAffine,Category.assoc]
  · exact Scheme.isoSpec_inv_naturality k

def homogeneousCubicAffineBaseChangeIso :
    HomogeneousCubicScheme (MvPolynomial.map k.appTop.hom F) (hF.map _) ≅
      pullback (homogeneousCubicSchemeι F hF ≫ threeProjectiveSpaceOverAffine S) k :=
  (homogeneousCubicCoefficientMap_affine_isPullback k F hF).isoPullback

@[reassoc] theorem homogeneousCubicAffineBaseChangeIso_hom_fst :
    (homogeneousCubicAffineBaseChangeIso k F hF).hom ≫ pullback.fst _ _ =
      homogeneousCubicCoefficientMap k.appTop.hom F hF :=
  (homogeneousCubicCoefficientMap_affine_isPullback k F hF).isoPullback_hom_fst

@[reassoc] theorem homogeneousCubicAffineBaseChangeIso_hom_snd :
    (homogeneousCubicAffineBaseChangeIso k F hF).hom ≫ pullback.snd _ _ =
      homogeneousCubicSchemeι (MvPolynomial.map k.appTop.hom F) (hF.map _) ≫
        threeProjectiveSpaceOverAffine T :=
  (homogeneousCubicCoefficientMap_affine_isPullback k F hF).isoPullback_hom_snd

end VasiuICM
#print axioms VasiuICM.homogeneousCubicCoefficientMap_affine_isPullback
#print axioms VasiuICM.homogeneousCubicAffineBaseChangeIso
