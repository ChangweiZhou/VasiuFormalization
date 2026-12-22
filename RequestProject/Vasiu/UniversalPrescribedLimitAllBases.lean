import RequestProject.Vasiu.UniversalPrescribedLimitFamily
import RequestProject.Vasiu.IntrinsicDrinfeldLowerBasis
import RequestProject.Vasiu.StandardModularUniversalMultiplicationEtale

/-! The actual limit family has all finite three-power bases, including the
trivial level one required by the original DVR receiver. Level one is derived
from the genuine original full three-basis, never supplied as extra data. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

theorem prescribedLimitFamily_exists_allThreePower_basis (n : ℕ) :
    ∃ P Q : SchemeHomOver (𝟙 (prescribedThreePowerLimitScheme R)) (prescribedLimitAbelianScheme R).hom,
      (prescribedLimitAbelianScheme R).toCommGroupSchemeOver.IsDrinfeldBasisOver (3^n) (𝟙 _) P Q := by
  cases n with
  | succ n =>
    exact ⟨prescribedLimitFamilyFirst R n,prescribedLimitFamilySecond R n,
      prescribedLimitFamily_isDrinfeldBasis R n⟩
  | zero =>
    let G := (universalAbelianScheme R).toCommGroupSchemeOver
    let t := prescribedThreePowerLimitBase R
    letI : SmoothOfRelativeDimension 1 G.hom := projectiveCurveToBase_smoothOfRelativeDimension R
    letI : Etale (G.torsion 3).hom :=
      universalAbelianScheme_torsion_etale R 3 (coordinateThree_isUnit R)
    letI : Etale (G.torsion 1).hom :=
      universalAbelianScheme_torsion_etale R 1 (by simpa using! (isUnit_one : IsUnit (1:CoordinateRing R)))
    let P₁ := G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (3/1) (universalIntrinsicFirst R)
    let Q₁ := G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (3/1) (universalIntrinsicSecond R)
    have hb₁ : G.IsDrinfeldBasisOver 1 (𝟙 _) P₁ Q₁ :=
      (universalIntrinsic_isDrinfeldBasis R).lower G (by norm_num) (one_dvd 3)
    let P := schemeHomOverComp t (Category.comp_id t) P₁
    let Q := schemeHomOverComp t (Category.comp_id t) Q₁
    have hb : G.IsDrinfeldBasisOver 1 t P Q :=
      hb₁.test_natural G (𝟙 _) t t (Category.comp_id t) 1 P₁ Q₁
    refine ⟨G.baseChangeLiftSection t P,G.baseChangeLiftSection t Q,?_⟩
    exact hb.actualBaseChange G t 1 P Q

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedLimitFamily_exists_allThreePower_basis
