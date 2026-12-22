import RequestProject.Vasiu.NativeTorsionSectionEqualityOpen
import RequestProject.Vasiu.UniversalThreePowerLowerThreeBasis
import RequestProject.Vasiu.UniversalPrescribedThreePowerPointsExt

/-! The ORIGINAL selected prescribed refinement is an open immersion into
its ORIGINAL universal basis algebra. Both sides of its defining equalities
are proved to be native three-torsion; its existing all-test lifting property
identifies the same cut with an étale diagonal cut. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
namespace PrescribedThreePowerAlgebra
variable {R : Type} [CommRing R] {r : ℕ} (D : PrescribedThreePowerAlgebra R r)

theorem cutMap_isOpenImmersion : IsOpenImmersion D.cutMap := by
  let C := threePowerBasisAlgebra R r
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  let t := Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) C.carrier))
  let P := G.toAnthropicRelativeGroupLaw.nsmul t (3^r) C.first
  let Q := G.toAnthropicRelativeGroupLaw.nsmul t (3^r) C.second
  let P' := schemeHomOverComp t (Category.comp_id t) (universalIntrinsicFirst R)
  let Q' := schemeHomOverComp t (Category.comp_id t) (universalIntrinsicSecond R)
  letI : Etale (G.torsion 3).hom := universalAbelianScheme_torsion_etale R 3
    (by simpa only [Nat.cast_ofNat] using! coordinateThree_isUnit R)
  have hb : G.IsDrinfeldBasisOver 3 t P Q := threePowerBasis_lowerThree R r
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

end PrescribedThreePowerAlgebra
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.PrescribedThreePowerAlgebra.cutMap_isOpenImmersion
