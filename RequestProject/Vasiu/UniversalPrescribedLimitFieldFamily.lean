import RequestProject.Vasiu.UniversalPrescribedLimitAllBases

/-! Every fraction-field point of the actual inverse limit pulls back the SAME
actual limit family and all its proved finite intrinsic bases. No geometric
closedness or supplied marking is required of this field point. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
variable {K : Type} [Field K]

def prescribedLimitFieldFamily (h : Spec (CommRingCat.of K) ⟶ prescribedThreePowerLimitScheme R) :
    AbelianSchemeCore (Spec (CommRingCat.of K)) :=
  (prescribedLimitAbelianScheme R).baseChange h

theorem prescribedLimitFieldFamily_relativeDimension
    (h : Spec (CommRingCat.of K) ⟶ prescribedThreePowerLimitScheme R) :
    SmoothOfRelativeDimension 1 (prescribedLimitFieldFamily R h).hom := by
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  change SmoothOfRelativeDimension 1 (pullback.snd (prescribedLimitAbelianScheme R).hom h)
  exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1) _ _
    (prescribedLimitAbelianScheme_relativeDimension R)

theorem prescribedLimitFieldFamily_allThreePower_basis
    (h : Spec (CommRingCat.of K) ⟶ prescribedThreePowerLimitScheme R) (n : ℕ) :
    ∃ P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (prescribedLimitFieldFamily R h).hom,
      (prescribedLimitFieldFamily R h).toCommGroupSchemeOver.IsDrinfeldBasisOver (3^n) (𝟙 _) P Q := by
  let G := (prescribedLimitAbelianScheme R).toCommGroupSchemeOver
  obtain ⟨P₀,Q₀,hb₀⟩ := prescribedLimitFamily_exists_allThreePower_basis R n
  let P := schemeHomOverComp h (Category.comp_id h) P₀
  let Q := schemeHomOverComp h (Category.comp_id h) Q₀
  have hb : G.IsDrinfeldBasisOver (3^n) h P Q :=
    hb₀.test_natural G (𝟙 _) h h (Category.comp_id h) (3^n) P₀ Q₀
  refine ⟨G.baseChangeLiftSection h P,G.baseChangeLiftSection h Q,?_⟩
  exact hb.actualBaseChange G h (3^n) P Q

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedLimitFieldFamily_relativeDimension
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedLimitFieldFamily_allThreePower_basis
