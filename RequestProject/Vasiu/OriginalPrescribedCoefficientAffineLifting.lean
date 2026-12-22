import RequestProject.Vasiu.OriginalPrescribedCoefficientStageMap
import RequestProject.Vasiu.MarkedCoefficientSectionLift
import RequestProject.Vasiu.IntrinsicDrinfeldBasisTestNaturality

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Affine-test lifting for the actual rational/integral stage square.
This is a genuine uniqueness statement, not an assumed cartesian square. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
variable {i : UnitDrinfeldLevel R} {j : UnitDrinfeldLevel S}
  (DR : OriginalPrescribedDrinfeldAlgebra R i) (DS : OriginalPrescribedDrinfeldAlgebra S j)
  (hn : i.val = j.val)

 theorem originalPrescribedCoefficient_affine_lifting
    (T : Type) [CommRing T] (u : Spec (.of T) ⟶ Spec (.of DR.carrier))
    (t : Spec (.of T) ⟶ Spec (.of (CoordinateRing S)))
    (hu : u ≫ DR.baseMap = t ≫ Spec.map (CommRingCat.ofHom (coordMap R S))) :
    ∃! l : Spec (.of T) ⟶ Spec (.of DS.carrier),
      l ≫ originalPrescribedCoefficientStageMap R S DR DS hn = u ∧ l ≫ DS.baseMap = t := by
  let F := Spec.map (CommRingCat.ofHom (coordMap R S))
  let M := universalMarkedPresentation R
  let N := universalMarkedPresentation S
  let hm := universalMarkedPresentation_map R S
  let PR := schemeHomOverComp u hu DR.first
  let QR := schemeHomOverComp u hu DR.second
  let PS := M.coefficientLiftSection (coordMap R S) N hm t PR
  let QS := M.coefficientLiftSection (coordMap R S) N hm t QR
  have hbR : (universalAbelianScheme R).toCommGroupSchemeOver.IsDrinfeldBasisOver i.val
      (t ≫ F) PR QR :=
    DR.basis.test_natural (universalAbelianScheme R).toCommGroupSchemeOver
      DR.baseMap (t ≫ F) u hu i.val DR.first DR.second
  have hbS : (universalAbelianScheme S).toCommGroupSchemeOver.IsDrinfeldBasisOver j.val t PS QS := by
    rw [← hn]
    exact M.coefficientLiftSection_basis (coordMap R S) N hm t i.val PR QR hbR
  have lowR (P : SchemeHomOver DR.baseMap (universalAbelianScheme R).hom)
      (v : SchemeHomOver (𝟙 _) (universalAbelianScheme R).hom)
      (hP : ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        DR.baseMap (i.val / 3) P).val = DR.baseMap ≫ v.val) :
      ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        (t ≫ F) (i.val / 3) (schemeHomOverComp u hu P)).val = (t ≫ F) ≫ v.val := by
    rw [(universalAbelianScheme R).toCommGroupSchemeOver.native_nsmul_val]
    change (u ≫ P.val) ≫ _ = _
    rw [Category.assoc, ← (universalAbelianScheme R).toCommGroupSchemeOver.native_nsmul_val,
      hP, ← Category.assoc, hu]
  have hPS : ((universalAbelianScheme S).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      t (j.val / 3) PS).val = t ≫ (universalIntrinsicFirst S).val := by
    rw [← hn]
    apply M.coefficientLiftSection_lower (coordMap R S) N hm t (i.val / 3) PR
      (schemeHomOverComp t (Category.comp_id t) (universalIntrinsicFirst S))
    change ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (t ≫ F) (i.val / 3) (schemeHomOverComp u hu DR.first)).val = _
    rw [lowR DR.first (universalIntrinsicFirst R) DR.first_lower]
    change (t ≫ F) ≫ (universalIntrinsicFirst R).val =
      (t ≫ (universalIntrinsicFirst S).val) ≫ originalUniversalCoefficientMap R S
    simp only [F, Category.assoc, originalUniversalCoefficientMap_first]
  have hQS : ((universalAbelianScheme S).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      t (j.val / 3) QS).val = t ≫ (universalIntrinsicSecond S).val := by
    rw [← hn]
    apply M.coefficientLiftSection_lower (coordMap R S) N hm t (i.val / 3) QR
      (schemeHomOverComp t (Category.comp_id t) (universalIntrinsicSecond S))
    change ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (t ≫ F) (i.val / 3) (schemeHomOverComp u hu DR.second)).val = _
    rw [lowR DR.second (universalIntrinsicSecond R) DR.second_lower]
    change (t ≫ F) ≫ (universalIntrinsicSecond R).val =
      (t ≫ (universalIntrinsicSecond S).val) ≫ originalUniversalCoefficientMap R S
    simp only [F, Category.assoc, originalUniversalCoefficientMap_second]
  obtain ⟨l, hl, uniqueS⟩ := existsUnique_originalPrescribed_point_of_basis_over
    S DS T t PS QS hbS hPS hQS
  have hmsp := originalPrescribedCoefficientStageMap_spec R S DR DS hn
  have hPproj := congrArg Subtype.val (M.coefficientProject_lift (coordMap R S) N hm t PR)
  have hQproj := congrArg Subtype.val (M.coefficientProject_lift (coordMap R S) N hm t QR)
  have hlowP := lowR DR.first (universalIntrinsicFirst R) DR.first_lower
  have hlowQ := lowR DR.second (universalIntrinsicSecond R) DR.second_lower
  obtain ⟨k, hk, uniqueR⟩ := existsUnique_originalPrescribed_point_of_basis_over
    R DR T (t ≫ F) PR QR hbR hlowP hlowQ
  have hcomp : l ≫ originalPrescribedCoefficientStageMap R S DR DS hn = u := by
    apply (uniqueR _ ?_).trans (uniqueR u ⟨hu, rfl, rfl⟩).symm
    refine ⟨?_, ?_, ?_⟩
    · rw [Category.assoc, hmsp.1, ← Category.assoc, hl.1]
    · rw [Category.assoc, hmsp.2.1, ← Category.assoc, hl.2.1]
      exact hPproj
    · rw [Category.assoc, hmsp.2.2, ← Category.assoc, hl.2.2]
      exact hQproj
  refine ⟨l, ⟨hcomp, hl.1⟩, ?_⟩
  intro l' hl'
  apply (uniqueS l' ?_).trans (uniqueS l hl).symm
  refine ⟨hl'.2, ?_, ?_⟩
  · have he : M.coefficientProjectSection (coordMap R S) N hm t
        (schemeHomOverComp l' hl'.2 DS.first) =
        M.coefficientProjectSection (coordMap R S) N hm t PS := by
      rw [M.coefficientProject_lift]
      apply Subtype.ext
      change (l' ≫ DS.first.val) ≫ originalUniversalCoefficientMap R S = u ≫ DR.first.val
      rw [Category.assoc, ← hmsp.2.1, ← Category.assoc, hl'.1]
    exact congrArg Subtype.val (M.coefficientProjectSection_injective (coordMap R S) N hm t he)
  · have he : M.coefficientProjectSection (coordMap R S) N hm t
        (schemeHomOverComp l' hl'.2 DS.second) =
        M.coefficientProjectSection (coordMap R S) N hm t QS := by
      rw [M.coefficientProject_lift]
      apply Subtype.ext
      change (l' ≫ DS.second.val) ≫ originalUniversalCoefficientMap R S = u ≫ DR.second.val
      rw [Category.assoc, ← hmsp.2.2, ← Category.assoc, hl'.1]
    exact congrArg Subtype.val (M.coefficientProjectSection_injective (coordMap R S) N hm t he)
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedCoefficient_affine_lifting
