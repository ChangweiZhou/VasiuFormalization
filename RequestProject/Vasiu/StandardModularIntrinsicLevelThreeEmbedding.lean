import RequestProject.Vasiu.WeierstrassCubicTriplingZeroFibreEmbedding
import RequestProject.Vasiu.StandardModularIntrinsicThreeTorsion
import RequestProject.Vasiu.StandardModularTriplingAffineDivisionCoordinates
import RequestProject.Vasiu.StandardModularIntrinsicLevelThreeSectionDefinitions

/-! # The nine level sections embed into the actual intrinsic kernel -/

noncomputable section


namespace VasiuICM.StandardModularFineLevelThreeScheme
open AlgebraicGeometry CategoryTheory Limits WeierstrassCubic WeierstrassCubic.Tripling
open StandardModularIntrinsicThreeTorsion StandardModularProjectiveTriplingZeroFibre
open StandardModularTriplingAffineDivision

local instance intrinsicEmbeddingElliptic : universalCurve.IsElliptic := universalCurve_isElliptic
local instance intrinsicEmbeddingExplicitElliptic :
    (Tripling.curve a1 a3 : WeierstrassCurve CoordinateRing).IsElliptic :=
  universalCurve_isElliptic

/-- The existing complete level basis, now valued in the genuine intrinsic kernel. -/
def intrinsicLevelBasisMorphism : constantLevelGroupScheme ⟶
    (projectiveTorsionScheme universalCurve 3).carrier :=
  levelBasisMorphism ≫ intrinsicThreeTorsionIso.inv

instance intrinsicLevelBasisMorphism_isIso : IsIso intrinsicLevelBasisMorphism := by
  dsimp only [intrinsicLevelBasisMorphism]
  infer_instance

@[reassoc] theorem intrinsicLevelBasisMorphism_over :
    intrinsicLevelBasisMorphism ≫ (projectiveTorsionScheme universalCurve 3).hom =
      constantLevelOver := by
  have hi : intrinsicThreeTorsionIso.hom ≫ threeTorsionOver =
      (projectiveTorsionScheme universalCurve 3).hom := intrinsicThreeTorsionIso_over
  rw [intrinsicLevelBasisMorphism, Category.assoc,
    ← hi, Iso.inv_hom_id_assoc, levelBasisMorphism_over]

def intrinsicLevelComponent (g : ZMod 3 × ZMod 3) :
    Spec (CommRingCat.of CoordinateRing) ⟶ constantLevelGroupScheme :=
  Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : ZMod 3 × ZMod 3 => CoordinateRing) g))

private def divisionSectionEval (i : Fin 4 × Bool) :
    AffineDivisionRing a1 a3 →+* CoordinateRing :=
  (universalTorsionData.evalPt i).comp affineDivisionEquiv.toRingHom

private theorem divisionSectionEval_affine (i : Fin 4 × Bool) :
    (divisionSectionEval i).comp (affineDivisionMap a1 a3) =
      (universalSectionAlg i).toRingHom := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      change universalTorsionData.evalPt i
        (affineDivisionEquiv (affineDivisionMap a1 a3
          (algebraMap CoordinateRing (AffineCoordinateRing universalCurve) a))) =
        universalSectionAlg i (algebraMap CoordinateRing (AffineCoordinateRing universalCurve) a)
      have hb : affineDivisionEquiv (affineDivisionMap a1 a3
          (algebraMap CoordinateRing (AffineCoordinateRing universalCurve) a)) =
          algebraMap CoordinateRing affineThreeTorsionAlgebra a := affineDivisionEquiv_base a
      rw [hb, (universalSectionAlg i).commutes]
      exact universalTorsionData.evalPt_am i a
    · change universalTorsionData.evalPt i
        (affineDivisionEquiv (affineDivisionMap a1 a3 (affineX rationalCurve))) =
        universalSectionAlg i (affineX universalCurve)
      rw [affineDivisionEquiv_X, universalTorsionData.evalPt_xgen, universalSectionAlg_X]
      rfl
  · change universalTorsionData.evalPt i
      (affineDivisionEquiv (affineDivisionMap a1 a3 (affineY rationalCurve))) =
      universalSectionAlg i (affineY universalCurve)
    rw [affineDivisionEquiv_Y, universalTorsionData.evalPt_ygen, universalSectionAlg_Y]
    rfl

private theorem levelComponent_origin (g : ZMod 3 × ZMod 3)
    (hg : toIdx g = Sum.inl ()) :
    intrinsicLevelComponent g ≫ levelBasisMorphism =
      coprod.inl ≫ torsionComponentsIso.hom := by
  simp only [intrinsicLevelComponent, levelBasisMorphism, ← Spec.map_comp,
    torsionComponentsIso, Iso.trans_hom, coprod.mapIso_hom, asIso_hom,
    Category.assoc, coprod.inl_map_assoc, Iso.refl_hom, Category.id_comp, coprodSpec_inl]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  exact totalPhi_apply_inl z g hg

private theorem levelComponent_affine (g : ZMod 3 × ZMod 3) (i : Fin 4 × Bool)
    (hg : toIdx g = Sum.inr i) :
    intrinsicLevelComponent g ≫ levelBasisMorphism =
      Spec.map (CommRingCat.ofHom (divisionSectionEval i)) ≫
        coprod.inr ≫ torsionComponentsIso.hom := by
  simp only [intrinsicLevelComponent, levelBasisMorphism, torsionComponentsIso,
    Iso.trans_hom, coprod.mapIso_hom, asIso_hom, Category.assoc,
    coprod.inr_map_assoc, coprodSpec_inr]
  change Spec.map _ ≫ Spec.map _ =
    Spec.map (CommRingCat.ofHom (divisionSectionEval i)) ≫
      Spec.map (CommRingCat.ofHom affineDivisionEquiv.symm.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (RingHom.snd CoordinateRing affineThreeTorsionAlgebra))
  simp only [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  change totalPhi z g = universalTorsionData.evalPt i
    (affineDivisionEquiv (affineDivisionEquiv.symm z.2))
  rw [AlgEquiv.apply_symm_apply]
  exact totalPhi_apply_inr z g i hg

private theorem intrinsicIso_inv_inclusion :
    intrinsicThreeTorsionIso.inv ≫ projectiveTorsionInclusion universalCurve 3 =
      torsionComponentsIso.inv ≫
        (zeroFibreComponentsIso a1 a3
          (StandardModularUniversalProjectiveCurve.triplingDiscriminant_isUnit ℚ) three_isUnit).hom ≫
        pullback.fst (StandardModularUniversalProjectiveCurve.projectiveTripling ℚ)
          (StandardModularUniversalProjectiveCurve.zeroSection ℚ) := by
  have hi : (intrinsicThreeTorsionZeroFibreIso a1 a3
      (StandardModularUniversalProjectiveCurve.triplingDiscriminant_isUnit ℚ) three_isUnit).hom ≫
      pullback.fst (StandardModularUniversalProjectiveCurve.projectiveTripling ℚ)
        (StandardModularUniversalProjectiveCurve.zeroSection ℚ) =
      projectiveTorsionInclusion universalCurve 3 :=
    intrinsicThreeTorsionZeroFibreIso_inclusion a1 a3
      (StandardModularUniversalProjectiveCurve.triplingDiscriminant_isUnit ℚ) three_isUnit
  rw [intrinsicThreeTorsionIso, Iso.trans_inv, Category.assoc,
    ← hi, Iso.inv_hom_id_assoc]
  simp only [zeroFibreIso, Iso.trans_inv, Iso.symm_inv, Category.assoc]

/-- Each component of the intrinsic level basis is the corresponding actual
projective section, including the origin. -/
@[reassoc] theorem intrinsicLevelBasisMorphism_component (g : ZMod 3 × ZMod 3) :
    intrinsicLevelComponent g ≫ intrinsicLevelBasisMorphism ≫
      projectiveTorsionInclusion universalCurve 3 = universalProjectiveSection (toIdx g) := by
  rw [intrinsicLevelBasisMorphism, Category.assoc, intrinsicIso_inv_inclusion]
  cases hg : toIdx g with
  | inl u =>
    cases u
    rw [← Category.assoc, levelComponent_origin g hg]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [zeroFibreComponentsIso, asIso_hom, zeroFibreComponentsMap,
      coprod.inl_desc_assoc]
    change zeroInfinityFibreMap a1 a3
      (StandardModularUniversalProjectiveCurve.triplingDiscriminant_isUnit ℚ) three_isUnit ≫
        pullback.fst (projectiveTripling a1 a3
          (StandardModularUniversalProjectiveCurve.triplingDiscriminant_isUnit ℚ))
          (zeroSection (curve a1 a3)) = yOriginSection universalCurve
    rw [zeroInfinityFibreMap_fst]
    exact (yOriginSection_eq_zeroSection universalCurve).symm
  | inr i =>
    rw [← Category.assoc, levelComponent_affine g i hg]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [zeroFibreComponentsIso, asIso_hom, zeroFibreComponentsMap,
      coprod.inr_desc_assoc]
    change Spec.map (CommRingCat.ofHom (divisionSectionEval i)) ≫
      zeroAffineFibreMap a1 a3
        (StandardModularUniversalProjectiveCurve.triplingDiscriminant_isUnit ℚ) ≫
        pullback.fst (projectiveTripling a1 a3
          (StandardModularUniversalProjectiveCurve.triplingDiscriminant_isUnit ℚ))
          (zeroSection (curve a1 a3)) = affineAlgSection universalCurve (universalSectionAlg i)
    rw [zeroAffineFibreMap_fst]
    change Spec.map (CommRingCat.ofHom (divisionSectionEval i)) ≫
      Spec.map (CommRingCat.ofHom (affineDivisionMap a1 a3)) ≫
        affineChartInclusion universalCurve = affineAlgSection universalCurve (universalSectionAlg i)
    simp only [affineAlgSection, ← Category.assoc, ← Spec.map_comp]
    congr 2
    exact CommRingCat.hom_ext (divisionSectionEval_affine i)

end VasiuICM.StandardModularFineLevelThreeScheme
