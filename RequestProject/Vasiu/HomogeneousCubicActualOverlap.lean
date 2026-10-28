import RequestProject.Vasiu.GlobalHomogeneousCubicScheme

/-! The literal common homogeneous quotient is the actual categorical
overlap of the two global cubic charts, including nilpotents. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R]
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) (i j : Fin 3)

theorem homogeneousCubicOverlapLeft_basicOpen_isPullback :
    IsPullback
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (homogeneousCubicOverlapIdeal F hF i j))))
      (Spec.map (CommRingCat.ofHom (homogeneousCubicOverlapQuotientLeft F hF i j)))
      (homogeneousCoordinateOverlapToLeft R i j)
      (homogeneousCubicChartToBasicOpen F hF i) := by
  refine (homogeneousCubicOverlapQuotientLeft_isPullback F hF i j).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (homogeneousCoordinateBasicOpenIso R i).symm ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · simp only [Iso.refl_hom, Category.id_comp]; rfl
  · simp only [Iso.refl_hom, Category.id_comp]; rfl

theorem homogeneousCubicOverlapRight_basicOpen_isPullback :
    IsPullback
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (homogeneousCubicOverlapIdeal F hF i j))))
      (Spec.map (CommRingCat.ofHom (homogeneousCubicOverlapQuotientRight F hF i j)))
      (homogeneousCoordinateOverlapToRight R i j)
      (homogeneousCubicChartToBasicOpen F hF j) := by
  refine (homogeneousCubicOverlapQuotientRight_isPullback F hF i j).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (homogeneousCoordinateBasicOpenIso R j).symm ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · simp only [Iso.refl_hom, Category.id_comp]; rfl
  · simp only [Iso.refl_hom, Category.id_comp]; rfl

@[reassoc] theorem homogeneousCubicOverlapToScheme_comm :
    Spec.map (CommRingCat.ofHom (homogeneousCubicOverlapQuotientLeft F hF i j)) ≫
      homogeneousCubicChartToScheme F hF i =
    Spec.map (CommRingCat.ofHom (homogeneousCubicOverlapQuotientRight F hF i j)) ≫
      homogeneousCubicChartToScheme F hF j := by
  rw [← cancel_mono (homogeneousCubicSchemeι F hF)]
  simp only [Category.assoc,homogeneousCubicChartToScheme_fac]
  rw [← Category.assoc,← (homogeneousCubicOverlapLeft_basicOpen_isPullback F hF i j).w,
    Category.assoc,(homogeneousCoordinateOpenOverlap_isPullback R i j).w,
    ← Category.assoc,(homogeneousCubicOverlapRight_basicOpen_isPullback F hF i j).w,
    Category.assoc]

theorem homogeneousCubicOverlapToScheme_isPullback :
    IsPullback
      (Spec.map (CommRingCat.ofHom (homogeneousCubicOverlapQuotientLeft F hF i j)))
      (Spec.map (CommRingCat.ofHom (homogeneousCubicOverlapQuotientRight F hF i j)))
      (homogeneousCubicChartToScheme F hF i)
      (homogeneousCubicChartToScheme F hF j) := by
  have H := (homogeneousCubicOverlapRight_basicOpen_isPullback F hF i j).paste_horiz
    (homogeneousCoordinateOpenOverlap_isPullback R i j)
  rw [(homogeneousCubicOverlapLeft_basicOpen_isPullback F hF i j).w,
    ← homogeneousCubicChartToScheme_fac F hF j] at H
  exact H.of_right (homogeneousCubicOverlapToScheme_comm F hF i j)
    (homogeneousCubicChartToScheme_isPullback F hF i)

end VasiuICM
#print axioms VasiuICM.homogeneousCubicOverlapToScheme_comm
#print axioms VasiuICM.homogeneousCubicOverlapToScheme_isPullback
