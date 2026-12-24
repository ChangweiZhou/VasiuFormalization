import RequestProject.Vasiu.AffineTranscendentalPointNotClosed
import RequestProject.Vasiu.DeuringThreeLocalizedTranscendence
import RequestProject.Vasiu.DeuringThreeGenericEvaluationSpecReadback

/-! The actual Deuring generic map has nonclosed image, by its literal
transcendental X-coordinate. No nonconstancy premise is added. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic RationalExtension
variable {K : Type u} [Field K] (a b : K) [(sourceCurve a b).IsElliptic]
local instance : IsIntegral (projectiveScheme (sourceCurve a b)) :=
  projectiveScheme_isIntegral (sourceCurve a b)
local instance : Nontrivial (LocalizedSource a b) :=
  nativeAffineXLocalization_nontrivial (sourceCurve a b)
local instance : _root_.IsReduced (LocalizedSource a b) := by
  apply (affine_isReduced_iff (CommRingCat.of (LocalizedSource a b))).mp
  exact isReduced_of_isOpenImmersion (nativePuncturedAffineChart (sourceCurve a b))

theorem nativeGenericImage_not_isClosed
    (z : Spec (projectiveScheme (sourceCurve a b)).functionField) :
    ¬ IsClosed ({(nativeLocalizedAffineGenericMap (sourceCurve a b) (targetCurve a b)
      (canonicalLocalizedAffineMap a b) z)} : Set (projectiveScheme (targetCurve a b))) := by
  let F := (projectiveScheme (sourceCurve a b)).functionField
  let ev : LocalizedSource a b →+* F := genericLocalizedAffineEvaluation a b
  letI : Algebra K F := (ev.comp (localizedBase a b)).toAlgebra
  have hinj : Function.Injective ev :=
    genericAffineOpenEvaluation_injective (nativePuncturedAffineChart (sourceCurve a b))
  have hbase : (algebraMap K F).comp (RingEquiv.refl K).toRingHom =
      ev.comp (algebraMap K (LocalizedSource a b)) := by
    ext r
    rfl
  have ht : Transcendental K (ev (outputX a b)) :=
    (transcendental_ringHom_iff_of_comp_eq (RingEquiv.refl K) ev hinj hbase).mpr
      (outputX_transcendental a b)
  let f : AffineCoordinateRing (targetCurve a b) →ₐ[K] F :=
    { ev.comp (localizedAffineRingHom a b) with
      commutes' := fun r => by
        change ev (localizedAffineRingHom a b
          (algebraMap K (AffineCoordinateRing (targetCurve a b)) r)) =
            ev (localizedBase a b r)
        rw [localizedAffineRingHom_base] }
  have hfx : f (affineX (targetCurve a b)) = ev (outputX a b) := by
    change ev (localizedAffineRingHom a b (affineX (targetCurve a b))) = _
    rw [localizedAffineRingHom_X]
  have hft : Algebra.FiniteType K (AffineCoordinateRing (targetCurve a b)) :=
    inferInstanceAs (Algebra.FiniteType K (targetCurve a b).toAffine.CoordinateRing)
  letI := hft
  have hn := not_isClosed_affinePoint_of_transcendental
    (affineChartInclusion (targetCurve a b)) f (affineX (targetCurve a b))
    (hfx.symm ▸ ht) z
  have hm : Spec.map (CommRingCat.ofHom f.toRingHom) ≫
      affineChartInclusion (targetCurve a b) =
      nativeLocalizedAffineGenericMap (sourceCurve a b) (targetCurve a b)
        (canonicalLocalizedAffineMap a b) := by
    change Spec.map (CommRingCat.ofHom (ev.comp (localizedAffineRingHom a b))) ≫ _ = _
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    change Spec.map (CommRingCat.ofHom (genericLocalizedAffineEvaluation a b)) ≫
      Spec.map (CommRingCat.ofHom (localizedAffineRingHom a b)) ≫ _ = _
    rw [genericLocalizedAffineEvaluation_spec]
    rfl
  rwa [hm] at hn

#print axioms nativeGenericImage_not_isClosed
end VasiuICM.DeuringThreeCandidate
