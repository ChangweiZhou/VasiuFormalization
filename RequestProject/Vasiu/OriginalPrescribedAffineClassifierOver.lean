import RequestProject.Vasiu.OriginalPrescribedDrinfeldBasisClassifier
import RequestProject.Vasiu.OriginalPrescribedDrinfeldPointsExt

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)

/-- The actual original classifier works over any affine coefficient map;
the algebra structure is recovered from that map, not supplied independently. -/
theorem existsUnique_originalPrescribed_point_of_basis_over
    (T : Type) [CommRing T] (t : Spec (.of T) ⟶ Spec (.of (CoordinateRing R)))
    (P Q : SchemeHomOver t (universalAbelianScheme R).hom)
    (hb : (universalAbelianScheme R).toCommGroupSchemeOver.IsDrinfeldBasisOver i.val t P Q)
    (hP : ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      t (i.val / 3) P).val = t ≫ (universalIntrinsicFirst R).val)
    (hQ : ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      t (i.val / 3) Q).val = t ≫ (universalIntrinsicSecond R).val) :
    ∃! l : Spec (.of T) ⟶ Spec (.of D.carrier),
      l ≫ D.baseMap = t ∧ l ≫ D.first.val = P.val ∧ l ≫ D.second.val = Q.val := by
  letI : Algebra (CoordinateRing R) T := (Spec.preimage t).hom.toAlgebra
  let g := Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T))
  have hg : g = t := Spec.map_preimage t
  let P' : SchemeHomOver g (universalAbelianScheme R).hom := ⟨P.val, P.property.trans hg.symm⟩
  let Q' : SchemeHomOver g (universalAbelianScheme R).hom := ⟨Q.val, Q.property.trans hg.symm⟩
  have hb' : (universalAbelianScheme R).toCommGroupSchemeOver.IsDrinfeldBasisOver i.val g P' Q' := by
    exact (AnthropicBasisRepresentationAux.isDrinfeldBasisOver_congr
      (universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw
      i.val hg P' Q' P Q rfl rfl).mpr hb
  have hP' : ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      g (i.val / 3) P').val = g ≫ (universalIntrinsicFirst R).val := by
    rw [(universalAbelianScheme R).toCommGroupSchemeOver.native_nsmul_val] at hP ⊢
    simpa only [P', hg] using! hP
  have hQ' : ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      g (i.val / 3) Q').val = g ≫ (universalIntrinsicSecond R).val := by
    rw [(universalAbelianScheme R).toCommGroupSchemeOver.native_nsmul_val] at hQ ⊢
    simpa only [Q', hg] using! hQ
  obtain ⟨l, hl, hlP, hlQ⟩ := exists_originalPrescribedDrinfeld_point_of_basis R T D P' Q' hb' hP' hQ'
  refine ⟨l, ⟨hl.trans hg, hlP, hlQ⟩, ?_⟩
  intro k hk
  exact D.points_ext k l (hk.1.trans hg.symm) hl
    (hk.2.1.trans hlP.symm) (hk.2.2.trans hlQ.symm)
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.existsUnique_originalPrescribed_point_of_basis_over
