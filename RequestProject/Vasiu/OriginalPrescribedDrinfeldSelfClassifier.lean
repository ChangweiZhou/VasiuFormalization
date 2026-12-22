import RequestProject.Vasiu.OriginalPrescribedDrinfeldBasisClassifier

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Classify actual markings on the original prescribed scheme itself.
The literal composite coefficient map is retained, not silently replaced. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
private theorem basis_change_base_eq {R : Type} [CommRing R]
    (G : CommGroupSchemeOver (Spec (CommRingCat.of R))) {T : Scheme}
    (s t : T ⟶ Spec (CommRingCat.of R)) (hst : s=t)
    (n : ℕ) (P Q : SchemeHomOver s G.hom)
    (hb : G.IsDrinfeldBasisOver n s P Q) :
    G.IsDrinfeldBasisOver n t
      ⟨P.val,P.property.trans hst⟩ ⟨Q.val,Q.property.trans hst⟩ := by
  subst t
  exact hb

variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)

theorem exists_originalPrescribedDrinfeld_selfMap_of_basis
    (P Q : SchemeHomOver D.baseMap (universalAbelianScheme R).hom)
    (hb : (universalAbelianScheme R).toCommGroupSchemeOver.IsDrinfeldBasisOver
      i.val D.baseMap P Q)
    (hP : ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      _ (i.val/3) P).val = D.baseMap ≫ (universalIntrinsicFirst R).val)
    (hQ : ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      _ (i.val/3) Q).val = D.baseMap ≫ (universalIntrinsicSecond R).val) :
    ∃ f : Spec (CommRingCat.of D.carrier) ⟶ Spec (CommRingCat.of D.carrier),
      f ≫ D.baseMap = D.baseMap ∧ f ≫ D.first.val = P.val ∧ f ≫ D.second.val = Q.val := by
  let P' : SchemeHomOver
      (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) D.carrier)))
      (universalAbelianScheme R).hom := ⟨P.val,P.property.trans D.baseMap_eq_spec⟩
  let Q' : SchemeHomOver
      (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) D.carrier)))
      (universalAbelianScheme R).hom := ⟨Q.val,Q.property.trans D.baseMap_eq_spec⟩
  have hb' : (universalAbelianScheme R).toCommGroupSchemeOver.IsDrinfeldBasisOver i.val
      (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) D.carrier))) P' Q' := by
    exact basis_change_base_eq (universalAbelianScheme R).toCommGroupSchemeOver
      D.baseMap _ D.baseMap_eq_spec i.val P Q hb
  have hP' : ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      _ (i.val/3) P').val =
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) D.carrier)) ≫
        (universalIntrinsicFirst R).val := by
    rw [CommGroupSchemeOver.native_nsmul_val]
    exact (CommGroupSchemeOver.native_nsmul_val _ D.baseMap (i.val/3) P).symm.trans
      (hP.trans (congrArg (fun t => t ≫ (universalIntrinsicFirst R).val) D.baseMap_eq_spec))
  have hQ' : ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      _ (i.val/3) Q').val =
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) D.carrier)) ≫
        (universalIntrinsicSecond R).val := by
    rw [CommGroupSchemeOver.native_nsmul_val]
    exact (CommGroupSchemeOver.native_nsmul_val _ D.baseMap (i.val/3) Q).symm.trans
      (hQ.trans (congrArg (fun t => t ≫ (universalIntrinsicSecond R).val) D.baseMap_eq_spec))
  obtain ⟨f,hf,hfP,hfQ⟩ := exists_originalPrescribedDrinfeld_point_of_basis R D.carrier D P' Q' hb' hP' hQ'
  exact ⟨f,hf.trans D.baseMap_eq_spec.symm,hfP,hfQ⟩

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.exists_originalPrescribedDrinfeld_selfMap_of_basis
