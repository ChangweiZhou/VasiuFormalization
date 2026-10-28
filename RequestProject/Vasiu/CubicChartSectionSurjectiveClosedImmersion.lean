import RequestProject.Vasiu.CubicChartCoordinateIdealPullback
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM

/-- Surjectivity of the literal original-section ring map implies native
appTop surjectivity, cancelling BOTH coefficient transports explicitly. -/
theorem cubicChartOriginalSectionMap_appTop_surjective
    {R : Type u} [CommRing R] {X : Scheme.{u}} (W : X.Opens)
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) (j : Fin 3)
    (ψ : W.toScheme ⟶ Spec (.of (HomogeneousCubicChartRing F hF j)))
    (hs : Function.Surjective (cubicChartOriginalSectionMap W F hF j ψ)) :
    Function.Surjective ψ.appTop := by
  intro b
  obtain ⟨a,ha⟩ := hs ((openRestrictionCoefficientIso W).hom b)
  refine ⟨(Scheme.ΓSpecIso (.of (HomogeneousCubicChartRing F hF j))).inv a,?_⟩
  apply (ConcreteCategory.bijective_of_isIso (openRestrictionCoefficientIso W).hom).1
  exact ha

/-- Affineness of the ACTUAL source open plus the checked literal section-map
surjectivity gives closed immersion of that SAME chart morphism. -/
theorem cubicChart_isClosedImmersion_of_originalSectionMap_surjective
    {R : Type u} [CommRing R] {X : Scheme.{u}} (W : X.Opens) [IsAffine W.toScheme]
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) (j : Fin 3)
    (ψ : W.toScheme ⟶ Spec (.of (HomogeneousCubicChartRing F hF j)))
    (hs : Function.Surjective (cubicChartOriginalSectionMap W F hF j ψ)) :
    IsClosedImmersion ψ :=
  IsClosedImmersion.of_surjective_of_isAffine ψ
    (cubicChartOriginalSectionMap_appTop_surjective W F hF j ψ hs)

end VasiuICM
#print axioms VasiuICM.cubicChart_isClosedImmersion_of_originalSectionMap_surjective
