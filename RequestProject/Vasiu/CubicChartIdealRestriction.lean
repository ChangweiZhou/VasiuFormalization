import RequestProject.Vasiu.CubicChartCoordinateIdealPullback
import RequestProject.Vasiu.OpenCoefficientRestrictionNaturality

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM

/-- The inverse-iso naturality already checked also gives the literal forward
coefficient comparison needed for the original carrier section rings. -/
theorem openRestrictionCoefficientIso_hom_naturality
    {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) :
    (openRestrictionCoefficientIso U).hom ≫ X.presheaf.map (homOfLE h).op =
      (X.homOfLE h).appTop ≫ (openRestrictionCoefficientIso V).hom := by
  apply (cancel_epi (openRestrictionCoefficientIso U).inv).mp
  calc
    (openRestrictionCoefficientIso U).inv ≫
        ((openRestrictionCoefficientIso U).hom ≫ X.presheaf.map (homOfLE h).op) =
      X.presheaf.map (homOfLE h).op := by simp
    _ = (X.presheaf.map (homOfLE h).op ≫ (openRestrictionCoefficientIso V).inv) ≫
        (openRestrictionCoefficientIso V).hom := by simp
    _ = ((openRestrictionCoefficientIso U).inv ≫ (X.homOfLE h).appTop) ≫
        (openRestrictionCoefficientIso V).hom := by rw [openRestrictionCoefficientIso_inv_naturality]
    _ = _ := Category.assoc _ _ _

/-- Restriction preserves the literal quotient-ring map, including both
native coefficient isomorphisms. -/
theorem cubicChartOriginalSectionMap_restrict
    {R : Type u} [CommRing R] {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U)
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) (j : Fin 3)
    (ψ : U.toScheme ⟶ Spec (.of (HomogeneousCubicChartRing F hF j))) :
    (X.presheaf.map (homOfLE h).op).hom.comp (cubicChartOriginalSectionMap U F hF j ψ) =
      cubicChartOriginalSectionMap V F hF j (X.homOfLE h ≫ ψ) := by
  have hc : ((Scheme.ΓSpecIso (.of (HomogeneousCubicChartRing F hF j))).inv ≫
      ψ.appTop ≫ (openRestrictionCoefficientIso U).hom) ≫ X.presheaf.map (homOfLE h).op =
      (Scheme.ΓSpecIso (.of (HomogeneousCubicChartRing F hF j))).inv ≫
        (X.homOfLE h ≫ ψ).appTop ≫ (openRestrictionCoefficientIso V).hom := by
    rw [Scheme.Hom.comp_appTop]
    simp only [Category.assoc]
    rw [openRestrictionCoefficientIso_hom_naturality]
  exact congrArg CommRingCat.Hom.hom hc

/-- Native stalk locality on the ORIGINAL affine open avoids changing to a
new model or identifying original ideals with arbitrary ofIdeals data. -/
theorem ideal_eq_original_of_local_restrictions {X : Scheme.{u}}
    (I : X.IdealSheafData) (U : X.affineOpens) (J : Ideal Γ(X,U.1))
    (hloc : ∀ p ∈ U.1, ∃ (V : X.affineOpens) (hVU : V.1 ≤ U.1), p ∈ V.1 ∧
      J.map (X.presheaf.map (homOfLE hVU).op).hom = I.ideal V) :
    J = I.ideal U := by
  apply U.2.ideal_ext_iff.mpr
  intro p hp
  obtain ⟨V,hVU,hpV,hV⟩ := hloc p hp
  have hh := congrArg (fun K : Ideal Γ(X,V.1) => K.map (X.presheaf.germ V.1 p hpV).hom) hV
  rw [← I.map_ideal hVU] at hh
  simpa only [Ideal.map_map,← CommRingCat.hom_comp,TopCat.Presheaf.germ_res'] using! hh

end VasiuICM
#print axioms VasiuICM.cubicChartOriginalSectionMap_restrict
#print axioms VasiuICM.ideal_eq_original_of_local_restrictions
