import RequestProject.Vasiu.CubicChartCoordinateIdealPullback
import Mathlib.AlgebraicGeometry.Morphisms.Finite

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

/-- Finiteness of the SAME chart morphism gives finiteness of its literal
quotient-ring to original-section-ring map, including both coefficient isos. -/
theorem cubicChartOriginalSectionMap_finite
    {R : Type u} [CommRing R] {X : Scheme.{u}} (W : X.Opens)
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) (j : Fin 3)
    (ψ : W.toScheme ⟶ Spec (.of (HomogeneousCubicChartRing F hF j))) [IsFinite ψ] :
    (cubicChartOriginalSectionMap W F hF j ψ).Finite := by
  have hΓ : ((Scheme.ΓSpecIso (.of (HomogeneousCubicChartRing F hF j))).inv.hom).Finite :=
    RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso _).2
  have hψ : ψ.appTop.hom.Finite := ψ.finite_app ⊤ (isAffineOpen_top _)
  have hW : (openRestrictionCoefficientIso W).hom.hom.Finite :=
    RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso _).2
  simpa only [cubicChartOriginalSectionMap,CommRingCat.hom_comp] using!
    (hW.comp hψ).comp hΓ

/-- This explicit toAlgebra action is exactly the one used by finite-module
Nakayama on the source chart, not a native pushforward-module action. -/
theorem cubicChartOriginalSectionMap_moduleFinite
    {R : Type u} [CommRing R] {X : Scheme.{u}} (W : X.Opens)
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) (j : Fin 3)
    (ψ : W.toScheme ⟶ Spec (.of (HomogeneousCubicChartRing F hF j))) [IsFinite ψ] :
    letI := (cubicChartOriginalSectionMap W F hF j ψ).toAlgebra
    Module.Finite (HomogeneousCubicChartRing F hF j) Γ(X,W) :=
  cubicChartOriginalSectionMap_finite W F hF j ψ

end VasiuICM
#print axioms VasiuICM.cubicChartOriginalSectionMap_moduleFinite
