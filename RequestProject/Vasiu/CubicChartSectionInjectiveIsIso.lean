import RequestProject.Vasiu.CubicChartSectionSurjectiveClosedImmersion
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM

/-- The original coefficient map detects the kernel of native appTop. -/
theorem cubicChartOriginalSectionMap_appTop_injective
    {R : Type u} [CommRing R] {X : Scheme.{u}} (W : X.Opens)
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) (j : Fin 3)
    (ψ : W.toScheme ⟶ Spec (.of (HomogeneousCubicChartRing F hF j)))
    (hs : Function.Injective (cubicChartOriginalSectionMap W F hF j ψ)) :
    Function.Injective ψ.appTop := by
  intro a b hab
  let e := Scheme.ΓSpecIso (.of (HomogeneousCubicChartRing F hF j))
  have hleft (c) : e.inv (e.hom c) = c := ConcreteCategory.congr_hom e.hom_inv_id c
  have hh : cubicChartOriginalSectionMap W F hF j ψ (e.hom a) =
      cubicChartOriginalSectionMap W F hF j ψ (e.hom b) := by
    change (openRestrictionCoefficientIso W).hom (ψ.appTop (e.inv (e.hom a))) =
      (openRestrictionCoefficientIso W).hom (ψ.appTop (e.inv (e.hom b)))
    rw [hleft,hleft,hab]
  exact (ConcreteCategory.bijective_of_isIso e.hom).1 (hs hh)

/-- Kernel injectivity upgrades the SAME closed chart immersion to an isomorphism. -/
theorem cubicChart_isIso_of_originalSectionMap_injective
    {R : Type u} [CommRing R] {X : Scheme.{u}} (W : X.Opens)
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) (j : Fin 3)
    (ψ : W.toScheme ⟶ Spec (.of (HomogeneousCubicChartRing F hF j)))
    [IsClosedImmersion ψ]
    (hs : Function.Injective (cubicChartOriginalSectionMap W F hF j ψ)) : IsIso ψ :=
  IsClosedImmersion.isIso_of_injective_of_isAffine
    (cubicChartOriginalSectionMap_appTop_injective W F hF j ψ hs)

end VasiuICM
#print axioms VasiuICM.cubicChart_isIso_of_originalSectionMap_injective
