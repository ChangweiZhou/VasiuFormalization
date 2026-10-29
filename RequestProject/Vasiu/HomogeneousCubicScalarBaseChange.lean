import RequestProject.Vasiu.HomogeneousCubicCoefficientGluing
import RequestProject.Vasiu.HomogeneousCubicCoefficientPreimage
import RequestProject.Vasiu.HomogeneousCubicChartScalarCartesian
import RequestProject.Vasiu.CubicChartStructuralConstants
import RequestProject.Vasiu.IsPullbackOfOpenCoverCharts

/-! The produced global coefficient map is genuinely Cartesian over scalar
base change. Exact chart inverse images and exact tensor squares are both
used; pointwise coverage alone is not substituted for a pullback proof. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

 def homogeneousCubicSchemeToSpec {R : Type u} [CommRing R]
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) :
    HomogeneousCubicScheme F hF ⟶ Spec (.of R) :=
  homogeneousCubicSchemeι F hF ≫ threeProjectiveSpaceToSpec R

variable {R : Type u} (S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3)

theorem homogeneousCubicCoefficientMap_isPullback :
    IsPullback (homogeneousCubicCoefficientMap (algebraMap R S) F hF)
      (homogeneousCubicSchemeToSpec (MvPolynomial.map (algebraMap R S) F) (hF.map _))
      (homogeneousCubicSchemeToSpec F hF)
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  apply isPullback_of_openCover_charts _ _ _ _
    (homogeneousCubicAffineOpenCover F hF).openCover
    (fun j => Spec (.of (HomogeneousCubicChartRing
      (MvPolynomial.map (algebraMap R S) F) (hF.map _) j)))
    (fun j => homogeneousCubicChartToScheme (MvPolynomial.map (algebraMap R S) F) (hF.map _) j)
    (fun j => Spec.map (CommRingCat.ofHom (homogeneousCubicChartCoefficientMap
      (algebraMap R S) F hF j)))
  · intro j
    exact (homogeneousCubicCoefficient_chart_isPullback (algebraMap R S) F hF
      (homogeneousCubicCoefficientMap (algebraMap R S) F hF)
      (homogeneousCubicCoefficientMap_chart (algebraMap R S) F hF) j).flip
  · intro j
    change IsPullback _
      (homogeneousCubicChartToScheme _ _ j ≫ homogeneousCubicSchemeι _ _ ≫
        threeProjectiveSpaceToSpec S)
      (homogeneousCubicChartToScheme F hF j ≫ homogeneousCubicSchemeι F hF ≫
        threeProjectiveSpaceToSpec R) _
    rw [homogeneousCubicChartToScheme_toSpec,homogeneousCubicChartToScheme_toSpec]
    exact (homogeneousCubicChartScalar_isPullback S F hF j).flip

def homogeneousCubicScalarBaseChangeIso :
    HomogeneousCubicScheme (MvPolynomial.map (algebraMap R S) F) (hF.map _) ≅
      pullback (homogeneousCubicSchemeToSpec F hF)
        (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  (homogeneousCubicCoefficientMap_isPullback S F hF).isoPullback

@[reassoc] theorem homogeneousCubicScalarBaseChangeIso_hom_fst :
    (homogeneousCubicScalarBaseChangeIso S F hF).hom ≫ pullback.fst _ _ =
      homogeneousCubicCoefficientMap (algebraMap R S) F hF :=
  (homogeneousCubicCoefficientMap_isPullback S F hF).isoPullback_hom_fst

@[reassoc] theorem homogeneousCubicScalarBaseChangeIso_hom_snd :
    (homogeneousCubicScalarBaseChangeIso S F hF).hom ≫ pullback.snd _ _ =
      homogeneousCubicSchemeToSpec (MvPolynomial.map (algebraMap R S) F) (hF.map _) :=
  (homogeneousCubicCoefficientMap_isPullback S F hF).isoPullback_hom_snd

end VasiuICM
#print axioms VasiuICM.homogeneousCubicCoefficientMap_isPullback
#print axioms VasiuICM.homogeneousCubicScalarBaseChangeIso
