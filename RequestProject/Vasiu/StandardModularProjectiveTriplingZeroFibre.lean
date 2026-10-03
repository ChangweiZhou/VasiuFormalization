import RequestProject.Vasiu.WeierstrassCubicTriplingZeroFibreSchemeIso
import RequestProject.Vasiu.StandardModularTriplingAffineDivision
import RequestProject.Vasiu.StandardModularUniversalProjectiveTripling

/-! # The actual rational tripling zero fibre is the existing torsion scheme

This compares the underlying scheme fibre of the constructed projective map
against its constructed zero section with the existing rational three-torsion
presentation. The isomorphism is over the original moduli coefficient ring.
The ambient curve is not assumed to be a group, so no categorical group-kernel
claim is made. No arbitrary cartesian base-change theorem is used.
-/
noncomputable section
namespace VasiuICM.StandardModularProjectiveTriplingZeroFibre
open AlgebraicGeometry CategoryTheory Limits
open WeierstrassCubic WeierstrassCubic.Tripling
open StandardModularFineLevelThreeScheme
local notation "A₃" => StandardModularFineLevelThreeScheme.CoordinateRing
local notation "D₃" => AffineDivisionRing a1 a3
local notation "T₃" => affineThreeTorsionAlgebra

/-- The literal rational affine polynomial comparison on spectra. -/
def affineTorsionSchemeIso : Spec (CommRingCat.of D₃) ≅ Spec (CommRingCat.of T₃) :=
  (Scheme.Spec.mapIso
    StandardModularTriplingAffineDivision.affineDivisionEquiv.toRingEquiv.toCommRingCatIso.op).symm

@[reassoc] theorem affineTorsionSchemeIso_over :
    affineTorsionSchemeIso.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A₃ T₃)) =
      Spec.map (CommRingCat.ofHom (algebraMap A₃ D₃)) := by
  change Spec.map (CommRingCat.ofHom
    StandardModularTriplingAffineDivision.affineDivisionEquiv.symm.toRingHom) ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact StandardModularTriplingAffineDivision.affineDivisionEquiv.symm.toAlgHom.comp_algebraMap

/-- The product presentation is identified by its actual two Spec inclusions. -/
def torsionComponentsIso : Spec (CommRingCat.of A₃) ⨿ Spec (CommRingCat.of D₃) ≅
    threeTorsionScheme :=
  coprod.mapIso (Iso.refl _) affineTorsionSchemeIso ≪≫
    asIso (coprodSpec A₃ T₃)

@[reassoc] theorem torsionComponentsIso_over :
    torsionComponentsIso.hom ≫ threeTorsionOver =
      coprod.desc (𝟙 (Spec (CommRingCat.of A₃)))
        (Spec.map (CommRingCat.ofHom (algebraMap A₃ D₃))) := by
  apply coprod.hom_ext
  · simp only [torsionComponentsIso, Iso.trans_hom, coprod.mapIso_hom,
      asIso_hom, Category.assoc, coprod.inl_map_assoc, Iso.refl_hom, Category.id_comp,
      coprodSpec_inl_assoc, coprod.inl_desc]
    rw [threeTorsionOver, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom (RingHom.id A₃)) = _
    exact Spec.map_id _
  · simp only [torsionComponentsIso, Iso.trans_hom, coprod.mapIso_hom,
      asIso_hom, Category.assoc, coprod.inr_map_assoc,
      coprodSpec_inr_assoc, coprod.inr_desc]
    rw [threeTorsionOver, ← Spec.map_comp]
    exact affineTorsionSchemeIso_over

/-- The exact underlying zero fibre of the actual universal projective map at R=Q. -/
def zeroFibreIso :
    pullback (StandardModularUniversalProjectiveCurve.projectiveTripling ℚ)
      (StandardModularUniversalProjectiveCurve.zeroSection ℚ) ≅ threeTorsionScheme :=
  (zeroFibreComponentsIso a1 a3
      (StandardModularUniversalProjectiveCurve.triplingDiscriminant_isUnit ℚ)
      StandardModularFineLevelThreeScheme.three_isUnit).symm ≪≫ torsionComponentsIso

/-- The comparison retains the existing rational moduli base and structure morphism. -/
@[reassoc] theorem zeroFibreIso_over :
    zeroFibreIso.hom ≫ threeTorsionOver =
      pullback.snd (StandardModularUniversalProjectiveCurve.projectiveTripling ℚ)
        (StandardModularUniversalProjectiveCurve.zeroSection ℚ) := by
  rw [zeroFibreIso, Iso.trans_hom, Category.assoc, torsionComponentsIso_over,
    ← zeroFibreComponentsIso_over a1 a3
      (StandardModularUniversalProjectiveCurve.triplingDiscriminant_isUnit ℚ)
      StandardModularFineLevelThreeScheme.three_isUnit,
    Iso.symm_hom, Iso.inv_hom_id_assoc]
  rfl

/-- Actual scheme comparison in Over(Spec A), with no ambient group-kernel assumption. -/
def zeroFibreOverIso :
    Over.mk (pullback.snd (StandardModularUniversalProjectiveCurve.projectiveTripling ℚ)
      (StandardModularUniversalProjectiveCurve.zeroSection ℚ)) ≅ Over.mk threeTorsionOver :=
  Over.isoMk zeroFibreIso zeroFibreIso_over

end VasiuICM.StandardModularProjectiveTriplingZeroFibre
#print axioms VasiuICM.StandardModularProjectiveTriplingZeroFibre.zeroFibreIso
#print axioms VasiuICM.StandardModularProjectiveTriplingZeroFibre.zeroFibreIso_over
#print axioms VasiuICM.StandardModularProjectiveTriplingZeroFibre.zeroFibreOverIso
