import RequestProject.Vasiu.HomogeneousCubicAffineBaseChange
import RequestProject.Vasiu.FilteredCubicInfinityCoefficientNaturality

/-! Exact filtered cubic base change over affine schemes, pointed by the
native infinity section. All polynomial equality transport is explicit. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {S T : Scheme.{u}} [IsAffine S] [IsAffine T] (k : T ⟶ S)

theorem homogeneousCubicCoefficientMapOfEq_affine_isPullback
    (F : MvPolynomial (Fin 3) Γ(S,⊤)) (hF : F.IsHomogeneous 3)
    (G : MvPolynomial (Fin 3) Γ(T,⊤)) (hG : G.IsHomogeneous 3)
    (e : MvPolynomial.map k.appTop.hom F = G) :
    IsPullback (homogeneousCubicCoefficientMapOfEq k.appTop.hom F hF G hG e)
      (homogeneousCubicSchemeι G hG ≫ threeProjectiveSpaceOverAffine T)
      (homogeneousCubicSchemeι F hF ≫ threeProjectiveSpaceOverAffine S) k := by
  subst G
  exact homogeneousCubicCoefficientMap_affine_isPullback k F hF

variable (a1 a2 a3 a4 a6 : Γ(S,⊤))

theorem filteredCubicCoefficientMap_affine_isPullback :
    IsPullback (filteredCubicCoefficientMap k.appTop.hom a1 a2 a3 a4 a6)
      (homogeneousCubicSchemeι _ (filteredWeierstrassCubic_homogeneous
        (k.appTop a1) (k.appTop a2) (k.appTop a3) (k.appTop a4) (k.appTop a6)) ≫
        threeProjectiveSpaceOverAffine T)
      (homogeneousCubicSchemeι _ (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) ≫
        threeProjectiveSpaceOverAffine S) k :=
  homogeneousCubicCoefficientMapOfEq_affine_isPullback k _ _ _ _
    (filteredWeierstrassCubic_map k.appTop.hom a1 a2 a3 a4 a6)

def filteredCubicAffineBaseChangeIso :
    HomogeneousCubicScheme _ (filteredWeierstrassCubic_homogeneous
      (k.appTop a1) (k.appTop a2) (k.appTop a3) (k.appTop a4) (k.appTop a6)) ≅
    pullback (homogeneousCubicSchemeι _
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) ≫ threeProjectiveSpaceOverAffine S) k :=
  (filteredCubicCoefficientMap_affine_isPullback k a1 a2 a3 a4 a6).isoPullback

@[reassoc] theorem filteredCubicAffineBaseChangeIso_hom_fst :
    (filteredCubicAffineBaseChangeIso k a1 a2 a3 a4 a6).hom ≫ pullback.fst _ _ =
      filteredCubicCoefficientMap k.appTop.hom a1 a2 a3 a4 a6 :=
  (filteredCubicCoefficientMap_affine_isPullback k a1 a2 a3 a4 a6).isoPullback_hom_fst

@[reassoc] theorem filteredCubicAffineBaseChangeIso_hom_snd :
    (filteredCubicAffineBaseChangeIso k a1 a2 a3 a4 a6).hom ≫ pullback.snd _ _ =
      homogeneousCubicSchemeι _ (filteredWeierstrassCubic_homogeneous
        (k.appTop a1) (k.appTop a2) (k.appTop a3) (k.appTop a4) (k.appTop a6)) ≫
          threeProjectiveSpaceOverAffine T :=
  (filteredCubicCoefficientMap_affine_isPullback k a1 a2 a3 a4 a6).isoPullback_hom_snd

theorem filteredCubicAffineBaseChangeIso_infinity :
    filteredCubicInfinity T (k.appTop a1) (k.appTop a2) (k.appTop a3)
      (k.appTop a4) (k.appTop a6) ≫
      (filteredCubicAffineBaseChangeIso k a1 a2 a3 a4 a6).hom =
    pullback.lift (k ≫ filteredCubicInfinity S a1 a2 a3 a4 a6) (𝟙 T)
      (by rw [Category.assoc,filteredCubicInfinity_over_affine,Category.comp_id,Category.id_comp]) := by
  apply pullback.hom_ext
  · simp only [Category.assoc,filteredCubicAffineBaseChangeIso_hom_fst,pullback.lift_fst]
    exact filteredCubicInfinity_coefficient_naturality k a1 a2 a3 a4 a6
  · simp only [Category.assoc,filteredCubicAffineBaseChangeIso_hom_snd,pullback.lift_snd]
    exact filteredCubicInfinity_over_affine T _ _ _ _ _
end VasiuICM
#print axioms VasiuICM.filteredCubicCoefficientMap_affine_isPullback
#print axioms VasiuICM.filteredCubicAffineBaseChangeIso
#print axioms VasiuICM.filteredCubicAffineBaseChangeIso_hom_fst
#print axioms VasiuICM.filteredCubicAffineBaseChangeIso_hom_snd
#print axioms VasiuICM.filteredCubicAffineBaseChangeIso_infinity
