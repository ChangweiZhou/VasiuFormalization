import RequestProject.Vasiu.HomogeneousProjectiveOpenOverlap
import RequestProject.Vasiu.HomogeneousCubicOverlapPullback
import RequestProject.Vasiu.HomogeneousCubicChartClosedImmersion
import RequestProject.Vasiu.OpenIdealSheafFiniteInf

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Both actual cubic chart ideals restrict to the kernel of the SAME
quotient map on the actual common homogeneous localization Spec. -/
theorem homogeneousCubicChartIdealSheaf_common_overlap
    {R : Type u} [CommRing R] (F : MvPolynomial (Fin 3) R)
    (hF : F.IsHomogeneous 3) (i j : Fin 3) :
    (homogeneousCubicChartToBasicOpen F hF i).ker.comap
        (homogeneousCoordinateOverlapToLeft R i j) =
      (homogeneousCubicChartToBasicOpen F hF j).ker.comap
        (homogeneousCoordinateOverlapToRight R i j) := by
  let H := homogeneousCoordinateOpenOverlap_isPullback R i j
  letI : IsOpenImmersion (homogeneousCoordinateOverlapToLeft R i j) := by
    rw [← H.isoPullback_hom_fst]
    infer_instance
  letI : IsOpenImmersion (homogeneousCoordinateOverlapToRight R i j) := by
    rw [← H.isoPullback_hom_snd]
    infer_instance
  let q := Spec.map (CommRingCat.ofHom
    (Ideal.Quotient.mk (homogeneousCubicOverlapIdeal F hF i j)))
  have HL : IsPullback q
      (Spec.map (CommRingCat.ofHom (homogeneousCubicOverlapQuotientLeft F hF i j)))
      (homogeneousCoordinateOverlapToLeft R i j)
      (homogeneousCubicChartToBasicOpen F hF i) := by
    refine (homogeneousCubicOverlapQuotientLeft_isPullback F hF i j).of_iso
      (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (homogeneousCoordinateBasicOpenIso R i).symm ?_ ?_ ?_ ?_
    · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl
    · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    · simp only [Iso.refl_hom, Category.id_comp]; rfl
    · simp only [Iso.refl_hom, Category.id_comp]; rfl
  have HR : IsPullback q
      (Spec.map (CommRingCat.ofHom (homogeneousCubicOverlapQuotientRight F hF i j)))
      (homogeneousCoordinateOverlapToRight R i j)
      (homogeneousCubicChartToBasicOpen F hF j) := by
    refine (homogeneousCubicOverlapQuotientRight_isPullback F hF i j).of_iso
      (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (homogeneousCoordinateBasicOpenIso R j).symm ?_ ?_ ?_ ?_
    · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl
    · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    · simp only [Iso.refl_hom, Category.id_comp]; rfl
    · simp only [Iso.refl_hom, Category.id_comp]; rfl
  exact (idealSheaf_ker_comap_of_isPullback_open
    (homogeneousCubicChartToBasicOpen F hF i) q _ _ HL).trans
      (idealSheaf_ker_comap_of_isPullback_open
        (homogeneousCubicChartToBasicOpen F hF j) q _ _ HR).symm

/-- Genuine scheme-level compatibility of the actual cubic chart kernel
ideal sheaves on the categorical intersection of the projective charts.
No reducedness, pointwise ideal equality, or supplied gluing premise occurs. -/
theorem homogeneousCubicChartIdealSheaf_compatible
    {R : Type u} [CommRing R] (F : MvPolynomial (Fin 3) R)
    (hF : F.IsHomogeneous 3) (i j : Fin 3) :
    (homogeneousCubicChartToBasicOpen F hF i).ker.comap
      (pullback.fst
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X i)).ι
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X j)).ι) =
    (homogeneousCubicChartToBasicOpen F hF j).ker.comap
      (pullback.snd
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X i)).ι
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X j)).ι) := by
  let H := homogeneousCoordinateOpenOverlap_isPullback R i j
  apply idealSheaf_comap_injective_of_iso H.isoPullback
  dsimp only
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    H.isoPullback_hom_fst, H.isoPullback_hom_snd]
  exact homogeneousCubicChartIdealSheaf_common_overlap F hF i j

end VasiuICM
#print axioms VasiuICM.homogeneousCubicChartIdealSheaf_common_overlap
#print axioms VasiuICM.homogeneousCubicChartIdealSheaf_compatible
