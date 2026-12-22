import RequestProject.Vasiu.IntegralTorsionCombinedEvaluation
import RequestProject.Vasiu.IntegralIntrinsicThreeTorsionLabels
import Mathlib.AlgebraicGeometry.Limits

/-! The literal finite coproduct of integral torsion components is the actual
intrinsic kernel. Component readbacks retain the original ambient sections. -/
noncomputable section
namespace VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionComponents
open AlgebraicGeometry CategoryTheory Limits
open WeierstrassCubic IntegralTorsionSections
variable (R : Type) [CommRing R]
local notation "A" => CoordinateRing R
local instance : (universalCurve R).IsElliptic := universalCurve_isElliptic R

def componentCoproductIso :
    (∐ fun _ : TorsionComponentIndex => Spec (CommRingCat.of A)) ≅ componentsScheme R :=
  asIso (sigmaSpec (fun _ : TorsionComponentIndex => CommRingCat.of A)) ≪≫
    Scheme.Spec.mapIso (combinedEvaluationEquiv R).toCommRingCatIso.op ≪≫
    (asIso (coprodSpec A ((universalTorsionData R).Alg))).symm

@[reassoc] theorem componentCoproductIso_origin :
    Sigma.ι (fun _ : TorsionComponentIndex => Spec (CommRingCat.of A)) (Sum.inl ()) ≫
      (componentCoproductIso R).hom =
    (coprod.inl : Spec (CommRingCat.of A) ⟶ componentsScheme R) := by
  apply (cancel_mono (coprodSpec A ((universalTorsionData R).Alg))).mp
  simp only [componentCoproductIso, Iso.trans_hom, Category.assoc, Iso.symm_hom,
    asIso_inv, IsIso.inv_hom_id, Category.comp_id, asIso_hom, ι_sigmaSpec_assoc, coprodSpec_inl]
  change Spec.map (CommRingCat.ofHom
    (Pi.evalRingHom (fun _ : TorsionComponentIndex => A) (Sum.inl ()))) ≫
      Spec.map (CommRingCat.ofHom (combinedEvaluation R)) = _
  rw [← Spec.map_comp]
  rfl

@[reassoc] theorem componentCoproductIso_affine (i : Fin 4 × Bool) :
    Sigma.ι (fun _ : TorsionComponentIndex => Spec (CommRingCat.of A)) (Sum.inr i) ≫
      (componentCoproductIso R).hom =
    Spec.map (CommRingCat.ofHom ((universalTorsionData R).evalPt i)) ≫
      (coprod.inr : Spec (CommRingCat.of ((universalTorsionData R).Alg)) ⟶ componentsScheme R) := by
  apply (cancel_mono (coprodSpec A ((universalTorsionData R).Alg))).mp
  simp only [componentCoproductIso, Iso.trans_hom, Category.assoc, Iso.symm_hom,
    asIso_inv, IsIso.inv_hom_id, Category.comp_id, asIso_hom, ι_sigmaSpec_assoc, coprodSpec_inr]
  change Spec.map (CommRingCat.ofHom
    (Pi.evalRingHom (fun _ : TorsionComponentIndex => A) (Sum.inr i))) ≫
      Spec.map (CommRingCat.ofHom (combinedEvaluation R)) =
    Spec.map (CommRingCat.ofHom ((universalTorsionData R).evalPt i)) ≫
      Spec.map (CommRingCat.ofHom (RingHom.snd A ((universalTorsionData R).Alg)))
  rw [← Spec.map_comp, ← Spec.map_comp]
  rfl

def intrinsicTorsionCoproductIso :
    (∐ fun _ : TorsionComponentIndex => Spec (CommRingCat.of A)) ≅
      (projectiveTorsionScheme (universalCurve R) 3).carrier :=
  componentCoproductIso R ≪≫ (intrinsicThreeTorsionComponentsIso R).symm

@[reassoc] theorem intrinsicTorsionCoproductIso_origin :
    Sigma.ι (fun _ : TorsionComponentIndex => Spec (CommRingCat.of A)) (Sum.inl ()) ≫
      (intrinsicTorsionCoproductIso R).hom ≫
      projectiveTorsionInclusion (universalCurve R) 3 = zeroSection (universalCurve R) := by
  simp only [intrinsicTorsionCoproductIso, Iso.trans_hom, Iso.symm_hom,
    ← Category.assoc, componentCoproductIso_origin]
  simpa only [Category.assoc] using! intrinsicComponents_infinity_inclusion R

@[reassoc] theorem intrinsicTorsionCoproductIso_affine (i : Fin 4 × Bool) :
    Sigma.ι (fun _ : TorsionComponentIndex => Spec (CommRingCat.of A)) (Sum.inr i) ≫
      (intrinsicTorsionCoproductIso R).hom ≫
      projectiveTorsionInclusion (universalCurve R) 3 =
    affineAlgSection (universalCurve R) (affineTorsionLabel R i) := by
  simp only [intrinsicTorsionCoproductIso, Iso.trans_hom, Iso.symm_hom,
    ← Category.assoc, componentCoproductIso_affine]
  simpa only [Category.assoc] using! intrinsicComponents_label_inclusion R i

end VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionComponents
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionComponents.intrinsicTorsionCoproductIso
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionComponents.intrinsicTorsionCoproductIso_origin
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionComponents.intrinsicTorsionCoproductIso_affine
