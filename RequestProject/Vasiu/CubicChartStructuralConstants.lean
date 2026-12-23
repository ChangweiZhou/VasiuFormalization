import RequestProject.Vasiu.GlobalHomogeneousCubicScheme
import RequestProject.Vasiu.OriginalOrderThreeFrameCoordinates
import RequestProject.Vasiu.HomogeneousCubicChartEquation
import RequestProject.Vasiu.ThreeCoordinatesRelativeStructure
import RequestProject.Vasiu.CubicChartCoordinateIdealPullback

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The actual quotient constants are exactly the structural map of the
genuine cubic chart, through native Proj degree-zero structure. -/
theorem homogeneousCubicChartToScheme_toSpec
    {R : Type u} [CommRing R] (F : MvPolynomial (Fin 3) R)
    (hF : F.IsHomogeneous 3) (j : Fin 3) :
    homogeneousCubicChartToScheme F hF j ≫ homogeneousCubicSchemeι F hF ≫
      threeProjectiveSpaceToSpec R =
      Spec.map (CommRingCat.ofHom (homogeneousCubicChartConstants F hF j)) := by
  rw [← Category.assoc,homogeneousCubicChartToScheme_fac]
  unfold homogeneousCubicChartToBasicOpen threeProjectiveSpaceToSpec
  simp only [Category.assoc]
  rw [Proj.basicOpenIsoSpec_inv_ι_assoc,
    Proj.awayι_toSpecZero_assoc]
  simp only [← Spec.map_comp,← CommRingCat.ofHom_comp,
    homogeneousCubicChartConstants,homogeneousCoordinateAwayConstants,RingHom.comp_assoc]

/-- Native open-scheme global coefficients map to the actual carrier section
ring by exactly appLE, including the image(top) equality transport. -/
theorem openRestrictionCoefficientIso_structure
    {S X : Scheme.{u}} (p : X ⟶ S) (U : X.Opens) :
    (U.ι ≫ p).appTop ≫ (openRestrictionCoefficientIso U).hom =
      p.appLE ⊤ U (by simp) := by
  rw [open_chart_structural_appTop]
  simp

/-- An actual over-base equality into Spec gives the literal coefficient
commutation after ΓSpec and open-restriction transports. -/
theorem originalSectionMap_comp_constants_of_over_base
    {S X : Scheme.{u}} (p : X ⟶ S) (U : X.Opens)
    {Q : Type u} [CommRing Q] (ρ : Γ(S,⊤) →+* Q)
    (ψ : U.toScheme ⟶ Spec (.of Q))
    (hψ : ψ ≫ Spec.map (CommRingCat.ofHom ρ) = U.ι ≫ p ≫ S.toSpecΓ) :
    (((Scheme.ΓSpecIso (.of Q)).inv ≫ ψ.appTop ≫
      (openRestrictionCoefficientIso U).hom).hom).comp ρ =
      (p.appLE ⊤ U (by simp)).hom := by
  have hh := congrArg (fun k => (Scheme.ΓSpecIso (Γ(S,⊤))).inv ≫ k.appTop) hψ
  simp only [Scheme.Hom.comp_appTop,← Category.assoc,
    ← Scheme.ΓSpecIso_inv_naturality] at hh
  have ht : (Scheme.ΓSpecIso (Γ(S,⊤))).inv ≫ S.toSpecΓ.appTop = 𝟙 _ := by
    rw [Scheme.toSpecΓ_appTop]
    exact Iso.inv_hom_id _
  rw [ht,Category.id_comp] at hh
  have hc := congrArg (fun k => k ≫ (openRestrictionCoefficientIso U).hom) hh
  try dsimp only at hc
  rw [← Scheme.Hom.comp_appTop U.ι p,openRestrictionCoefficientIso_structure] at hc
  simp only [Category.assoc] at hc
  exact congrArg CommRingCat.Hom.hom hc

/-- SAME global cubic factor and SAME γ yield the structural constants
identity. No assumption identifies quotient constants with the base map. -/
theorem cubicChartOriginalSectionMap_comp_constants
    {S X : Scheme.{u}} [IsAffine S] (p : X ⟶ S) (U : X.Opens)
    (F : MvPolynomial (Fin 3) Γ(S,⊤)) (hF : F.IsHomogeneous 3) (j : Fin 3)
    (g : X ⟶ HomogeneousCubicScheme F hF)
    (hover : g ≫ (homogeneousCubicSchemeι F hF ≫ threeProjectiveSpaceOverAffine S) = p)
    (ψ : U.toScheme ⟶ Spec (.of (HomogeneousCubicChartRing F hF j)))
    (hψ : ψ ≫ homogeneousCubicChartToScheme F hF j = U.ι ≫ g) :
    (cubicChartOriginalSectionMap U F hF j ψ).comp
      (homogeneousCubicChartConstants F hF j) = (p.appLE ⊤ U (by simp)).hom := by
  apply originalSectionMap_comp_constants_of_over_base p U
  have hb : g ≫ homogeneousCubicSchemeι F hF ≫ threeProjectiveSpaceToSpec Γ(S,⊤) =
      p ≫ S.toSpecΓ := by
    have hh := congrArg (fun k => k ≫ S.isoSpec.hom) hover
    simpa only [threeProjectiveSpaceOverAffine,Category.assoc,
      Scheme.isoSpec_hom,Scheme.isoSpec_inv_toSpecΓ,Category.comp_id] using! hh
  rw [← homogeneousCubicChartToScheme_toSpec F hF j]
  rw [← Category.assoc ψ, hψ]
  simp only [Category.assoc]
  rw [hb]

end VasiuICM
#print axioms VasiuICM.cubicChartOriginalSectionMap_comp_constants
