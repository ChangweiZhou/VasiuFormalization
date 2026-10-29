import RequestProject.Vasiu.UniversalPrescribedAffineLimit
import RequestProject.Vasiu.UniversalPrescribedDiagramMarkings

/-! Actual full finite-level bases over the affine limit, still on the SAME
original universal group. These are literal pullbacks of the finite-stage
sections and retain the original prescribed level-three marking. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

def prescribedLimitFirst (r : ℕ) :
    SchemeHomOver (prescribedThreePowerLimitBase R) (universalAbelianScheme R).hom :=
  schemeHomOverComp (prescribedThreePowerLimitProjection R r)
    (prescribedThreePowerLimitProjection_over R r) (prescribedThreePowerAlgebra R r).first

def prescribedLimitSecond (r : ℕ) :
    SchemeHomOver (prescribedThreePowerLimitBase R) (universalAbelianScheme R).hom :=
  schemeHomOverComp (prescribedThreePowerLimitProjection R r)
    (prescribedThreePowerLimitProjection_over R r) (prescribedThreePowerAlgebra R r).second

theorem prescribedLimit_isDrinfeldBasis (r : ℕ) :
    (universalAbelianScheme R).toCommGroupSchemeOver.IsDrinfeldBasisOver (3^(r+1))
      (prescribedThreePowerLimitBase R) (prescribedLimitFirst R r) (prescribedLimitSecond R r) :=
  (prescribedThreePowerAlgebra R r).basis.test_natural
    (universalAbelianScheme R).toCommGroupSchemeOver
    (prescribedThreePowerAlgebra R r).baseMap (prescribedThreePowerLimitBase R)
    (prescribedThreePowerLimitProjection R r) (prescribedThreePowerLimitProjection_over R r)
    _ (prescribedThreePowerAlgebra R r).first (prescribedThreePowerAlgebra R r).second

theorem prescribedLimitFirst_coherence {i j : ℕ} (h : i ≤ j) :
    prescribedLimitFirst R i =
      (universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        (prescribedThreePowerLimitBase R) (3^(j-i)) (prescribedLimitFirst R j) := by
  apply Subtype.ext
  rw [CommGroupSchemeOver.native_nsmul_val]
  change prescribedThreePowerLimitProjection R i ≫ (prescribedThreePowerAlgebra R i).first.val =
    (prescribedThreePowerLimitProjection R j ≫ (prescribedThreePowerAlgebra R j).first.val) ≫ _
  rw [← prescribedThreePowerLimitProjection_compat R h,Category.assoc,
    prescribedThreePowerTransitionLE_first,CommGroupSchemeOver.native_nsmul_val,← Category.assoc]

theorem prescribedLimitSecond_coherence {i j : ℕ} (h : i ≤ j) :
    prescribedLimitSecond R i =
      (universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        (prescribedThreePowerLimitBase R) (3^(j-i)) (prescribedLimitSecond R j) := by
  apply Subtype.ext
  rw [CommGroupSchemeOver.native_nsmul_val]
  change prescribedThreePowerLimitProjection R i ≫ (prescribedThreePowerAlgebra R i).second.val =
    (prescribedThreePowerLimitProjection R j ≫ (prescribedThreePowerAlgebra R j).second.val) ≫ _
  rw [← prescribedThreePowerLimitProjection_compat R h,Category.assoc,
    prescribedThreePowerTransitionLE_second,CommGroupSchemeOver.native_nsmul_val,← Category.assoc]

theorem prescribedLimitFirst_lower (r : ℕ) :
    ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (prescribedThreePowerLimitBase R) (3^r) (prescribedLimitFirst R r)).val =
        prescribedThreePowerLimitBase R ≫ (universalIntrinsicFirst R).val := by
  rw [CommGroupSchemeOver.native_nsmul_val]
  change (prescribedThreePowerLimitProjection R r ≫ (prescribedThreePowerAlgebra R r).first.val) ≫ _ = _
  rw [Category.assoc,← CommGroupSchemeOver.native_nsmul_val,
    PrescribedThreePowerAlgebra.first_lower,← Category.assoc,prescribedThreePowerLimitProjection_over]

theorem prescribedLimitSecond_lower (r : ℕ) :
    ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (prescribedThreePowerLimitBase R) (3^r) (prescribedLimitSecond R r)).val =
        prescribedThreePowerLimitBase R ≫ (universalIntrinsicSecond R).val := by
  rw [CommGroupSchemeOver.native_nsmul_val]
  change (prescribedThreePowerLimitProjection R r ≫ (prescribedThreePowerAlgebra R r).second.val) ≫ _ = _
  rw [Category.assoc,← CommGroupSchemeOver.native_nsmul_val,
    PrescribedThreePowerAlgebra.second_lower,← Category.assoc,prescribedThreePowerLimitProjection_over]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedLimit_isDrinfeldBasis
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedLimitFirst_coherence
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedLimitSecond_coherence
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedLimitFirst_lower
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedLimitSecond_lower
