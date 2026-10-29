import RequestProject.Vasiu.DeuringThreeOriginKernelProduct
import Mathlib.AlgebraicGeometry.Limits

/-! The actual local kernel scheme is the coproduct of the original two
labeled field sections. The maps into the H-neighborhood are read literally. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.DeuringThreeCandidate
variable {K : Type u} [Field K] (a b : K) [(sourceCurve a b).IsElliptic]

def originKernelSplitSchemeIso :
    Spec (CommRingCat.of K) ⨿ Spec (CommRingCat.of K) ≅
      Spec (CommRingCat.of (OriginKernelQuotient a b)) :=
  asIso (coprodSpec K K) ≪≫
    Scheme.Spec.mapIso (originKernelProductRingEquiv a b).toCommRingCatIso.op

@[reassoc] theorem originKernelSplitSchemeIso_inl :
    coprod.inl ≫ (originKernelSplitSchemeIso a b).hom =
      Spec.map (CommRingCat.ofHom (originKernelEvaluation a b)) := by
  simp only [originKernelSplitSchemeIso, Iso.trans_hom, asIso_hom,
    coprodSpec_inl_assoc]
  change Spec.map (CommRingCat.ofHom (RingHom.fst K K)) ≫
    Spec.map (CommRingCat.ofHom (originKernelProductRingEquiv a b).toRingHom) = _
  rw [← Spec.map_comp]
  rfl

@[reassoc] theorem originKernelSplitSchemeIso_inr :
    coprod.inr ≫ (originKernelSplitSchemeIso a b).hom =
      Spec.map (CommRingCat.ofHom (negativeOriginKernelEvaluation a b)) := by
  simp only [originKernelSplitSchemeIso, Iso.trans_hom, asIso_hom,
    coprodSpec_inr_assoc]
  change Spec.map (CommRingCat.ofHom (RingHom.snd K K)) ≫
    Spec.map (CommRingCat.ofHom (originKernelProductRingEquiv a b).toRingHom) = _
  rw [← Spec.map_comp]
  rfl

@[reassoc] theorem originKernelSplitSchemeIso_inl_localization :
    coprod.inl ≫ (originKernelSplitSchemeIso a b).hom ≫
      Spec.map (CommRingCat.ofHom (originKernelQuotientMap a b)) =
      Spec.map (CommRingCat.ofHom (originEvaluation a b)) := by
  rw [originKernelSplitSchemeIso_inl_assoc, ← Spec.map_comp]
  rfl

@[reassoc] theorem originKernelSplitSchemeIso_inr_localization :
    coprod.inr ≫ (originKernelSplitSchemeIso a b).hom ≫
      Spec.map (CommRingCat.ofHom (originKernelQuotientMap a b)) =
      Spec.map (CommRingCat.ofHom (negativeKernelEvaluation a b)) := by
  rw [originKernelSplitSchemeIso_inr_assoc, ← Spec.map_comp]
  rfl

#print axioms originKernelSplitSchemeIso
#print axioms originKernelSplitSchemeIso_inl_localization
#print axioms originKernelSplitSchemeIso_inr_localization
end VasiuICM.DeuringThreeCandidate
