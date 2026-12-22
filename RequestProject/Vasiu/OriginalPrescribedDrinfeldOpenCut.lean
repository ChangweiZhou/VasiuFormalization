import RequestProject.Vasiu.OriginalPrescribedDrinfeldAlgebraChoice
import RequestProject.Vasiu.NativeTorsionSectionEqualityOpen
import RequestProject.Vasiu.ThreePowerSectionTransitionArithmetic

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The SAME prescribed refinement of the ORIGINAL arbitrary invertible-level
package is an open cut. Its lower level-three basis is produced from the
original universal full basis, not supplied as an additional premise. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

theorem originalDrinfeldPackage_lowerThree (i : UnitDrinfeldLevel R) (hthree : 3 ∣ i.val) :
    let C := (universalDrinfeldPackage R i).B₀
    let G := (universalAbelianScheme R).toCommGroupSchemeOver
    let t := Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) C))
    G.IsDrinfeldBasisOver 3 t
      (G.toAnthropicRelativeGroupLaw.nsmul t (i.val/3) (universalDrinfeldPackage R i).univ.1.1)
      (G.toAnthropicRelativeGroupLaw.nsmul t (i.val/3) (universalDrinfeldPackage R i).univ.1.2) := by
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  letI : SmoothOfRelativeDimension 1 G.hom := projectiveCurveToBase_smoothOfRelativeDimension R
  letI : Etale (G.torsion 3).hom := universalAbelianScheme_torsion_etale R 3
    (by simpa only [Nat.cast_ofNat] using! coordinateThree_isUnit R)
  letI : Etale (G.torsion i.val).hom := universalAbelianScheme_torsion_etale R i.val i.isUnit
  exact CommGroupSchemeOver.IsDrinfeldBasisOver.lower_schemeTest G _ (by decide : 2 ≤ 3) i.two_le hthree
    (universalDrinfeldPackage R i).univ.2

namespace OriginalPrescribedDrinfeldAlgebra
variable {R} {i : UnitDrinfeldLevel R} (D : OriginalPrescribedDrinfeldAlgebra R i)

theorem cutMap_lower :
    (D.cutMap ≫ ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      _ (i.val/3) (universalDrinfeldPackage R i).univ.1.1).val =
        D.baseMap ≫ (universalIntrinsicFirst R).val) ∧
    (D.cutMap ≫ ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      _ (i.val/3) (universalDrinfeldPackage R i).univ.1.2).val =
        D.baseMap ≫ (universalIntrinsicSecond R).val) := by
  constructor
  · have h := D.first_lower
    rw [CommGroupSchemeOver.native_nsmul_val] at h ⊢
    change (D.cutMap ≫ (universalDrinfeldPackage R i).univ.1.1.val) ≫ _ = _ at h
    exact (Category.assoc _ _ _).symm.trans h
  · have h := D.second_lower
    rw [CommGroupSchemeOver.native_nsmul_val] at h ⊢
    change (D.cutMap ≫ (universalDrinfeldPackage R i).univ.1.2.val) ≫ _ = _ at h
    exact (Category.assoc _ _ _).symm.trans h

theorem cutMap_isOpenImmersion (hthree : 3 ∣ i.val) : IsOpenImmersion D.cutMap := by
  let C := (universalDrinfeldPackage R i).B₀
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  let t := Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) C))
  let P := G.toAnthropicRelativeGroupLaw.nsmul t (i.val/3) (universalDrinfeldPackage R i).univ.1.1
  let Q := G.toAnthropicRelativeGroupLaw.nsmul t (i.val/3) (universalDrinfeldPackage R i).univ.1.2
  let P' := schemeHomOverComp t (Category.comp_id t) (universalIntrinsicFirst R)
  let Q' := schemeHomOverComp t (Category.comp_id t) (universalIntrinsicSecond R)
  letI : Etale (G.torsion 3).hom := universalAbelianScheme_torsion_etale R 3
    (by simpa only [Nat.cast_ofNat] using! coordinateThree_isUnit R)
  have hb : G.IsDrinfeldBasisOver 3 t P Q := originalDrinfeldPackage_lowerThree R i hthree
  have hb' : G.IsDrinfeldBasisOver 3 t P' Q' :=
    (universalIntrinsic_isDrinfeldBasis R).test_natural G (𝟙 _) t t (Category.comp_id t)
      3 (universalIntrinsicFirst R) (universalIntrinsicSecond R)
  have hp := hb.generators_pow_eq_one G t (by decide : 2 ≤ 3)
  have hp' := hb'.generators_pow_eq_one G t (by decide : 2 ≤ 3)
  apply G.torsionSectionEqualityRepresenter_isOpenImmersion t 3 P Q hp.1 hp.2
    P' Q' hp'.1 hp'.2 D.cutMap
  · change D.cutMap ≫ P.val = D.cutMap ≫ t ≫ (universalIntrinsicFirst R).val
    exact D.cutMap_lower.1.trans (Category.assoc _ _ _)
  · change D.cutMap ≫ Q.val = D.cutMap ≫ t ≫ (universalIntrinsicSecond R).val
    exact D.cutMap_lower.2.trans (Category.assoc _ _ _)
  · intro Z v
    change (v ≫ P.val = v ≫ t ≫ (universalIntrinsicFirst R).val ∧
      v ≫ Q.val = v ≫ t ≫ (universalIntrinsicSecond R).val) ↔ _
    simpa only [Category.assoc] using! D.lifting_iff Z v

end OriginalPrescribedDrinfeldAlgebra
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalDrinfeldPackage_lowerThree
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.OriginalPrescribedDrinfeldAlgebra.cutMap_lower
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.OriginalPrescribedDrinfeldAlgebra.cutMap_isOpenImmersion
