import RequestProject.Vasiu.DeuringThreeOriginKernelPullback
import RequestProject.Vasiu.DeuringThreeGlobalKernelOpenCover

/-! The literal local quotient maps openly into the kernel of the SAME global
extension. Its image is exactly the inverse image of the actual H-neighborhood. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic RationalExtension
variable {K : Type u} [Field K] (a b : K) [(sourceCurve a b).IsElliptic]
local instance : IsIntegral (projectiveScheme (sourceCurve a b)) :=
  projectiveScheme_isIntegral (sourceCurve a b)
local instance : Scheme.IsSeparated (projectiveScheme (targetCurve a b)) := by
  change Scheme.IsSeparated (Proj (degree (targetCurve a b)))
  infer_instance
local instance : Nontrivial (LocalizedOrigin a b) := (originEvaluation a b).domain_nontrivial
local instance : Nonempty (originNeighborhood a b) := by
  unfold originNeighborhood
  infer_instance
variable (g : projectiveScheme (sourceCurve a b) ⟶ projectiveScheme (targetCurve a b))
  (hgeneric : (projectiveScheme (sourceCurve a b)).fromSpecStalk
      (_root_.genericPoint (projectiveScheme (sourceCurve a b))) ≫ g =
    nativeLocalizedAffineGenericMap (sourceCurve a b) (targetCurve a b)
      (canonicalLocalizedAffineMap a b))

include hgeneric in
theorem globalExtension_origin_readback :
    originNeighborhoodInclusion a b ≫ g = originNeighborhoodMap a b :=
  global_extension_open_readback (originNeighborhoodInclusion a b) g
    (originNeighborhoodMap a b) (hgeneric.trans (genericOriginAgreement a b))

theorem originKernelQuotient_isPullback :
    IsPullback (Spec.map (CommRingCat.ofHom (originKernelQuotientMap a b)))
      (Spec.map (CommRingCat.ofHom (originKernelBase a b)))
      (originNeighborhoodMap a b) (yOriginSection (targetCurve a b)) := by
  apply (IsPullback.of_hasPullback (originNeighborhoodMap a b)
    (yOriginSection (targetCurve a b))).of_iso' (originKernelPullbackIso a b)
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · simpa using! originKernelPullbackIso_fst a b
  · simpa using! originKernelPullbackIso_over a b
  · simp
  · simp

include hgeneric in
theorem originKernelQuotient_global_condition :
    (Spec.map (CommRingCat.ofHom (originKernelQuotientMap a b)) ≫
      originNeighborhoodInclusion a b) ≫ g =
    Spec.map (CommRingCat.ofHom (originKernelBase a b)) ≫ yOriginSection (targetCurve a b) := by
  rw [Category.assoc, globalExtension_origin_readback a b g hgeneric]
  exact (originKernelQuotient_isPullback a b).w

def globalKernelOriginChart : Spec (CommRingCat.of (OriginKernelQuotient a b)) ⟶
    GlobalKernel a b g :=
  pullback.lift (Spec.map (CommRingCat.ofHom (originKernelQuotientMap a b)) ≫
      originNeighborhoodInclusion a b)
    (Spec.map (CommRingCat.ofHom (originKernelBase a b)))
    (originKernelQuotient_global_condition a b g hgeneric)

@[reassoc] theorem globalKernelOriginChart_fst :
    globalKernelOriginChart a b g hgeneric ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (originKernelQuotientMap a b)) ≫
        originNeighborhoodInclusion a b := by
  simp only [globalKernelOriginChart, pullback.lift_fst]

@[reassoc] theorem globalKernelOriginChart_snd :
    globalKernelOriginChart a b g hgeneric ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (originKernelBase a b)) := by
  simp only [globalKernelOriginChart, pullback.lift_snd]

theorem globalKernelOriginChart_isPullback :
    IsPullback (globalKernelOriginChart a b g hgeneric)
      (Spec.map (CommRingCat.ofHom (originKernelQuotientMap a b)))
      (pullback.fst g (yOriginSection (targetCurve a b)))
      (originNeighborhoodInclusion a b) := by
  apply IsPullback.of_right _ (globalKernelOriginChart_fst a b g hgeneric)
    (IsPullback.of_hasPullback g (yOriginSection (targetCurve a b))).flip
  rw [globalKernelOriginChart_snd, globalExtension_origin_readback a b g hgeneric]
  exact (originKernelQuotient_isPullback a b).flip

instance globalKernelOriginChart_isOpenImmersion :
    IsOpenImmersion (globalKernelOriginChart a b g hgeneric) := by
  rw [← (globalKernelOriginChart_isPullback a b g hgeneric).isoPullback_hom_fst]
  infer_instance

theorem globalKernelOriginChart_opensRange :
    (globalKernelOriginChart a b g hgeneric).opensRange =
      pullback.fst g (yOriginSection (targetCurve a b)) ⁻¹ᵁ
        (originNeighborhoodInclusion a b).opensRange := by
  have he : (globalKernelOriginChart a b g hgeneric).opensRange =
      ((globalKernelOriginChart_isPullback a b g hgeneric).isoPullback.hom ≫
        pullback.fst (pullback.fst g (yOriginSection (targetCurve a b)))
          (originNeighborhoodInclusion a b)).opensRange := by
    apply TopologicalSpace.Opens.ext
    change Set.range (globalKernelOriginChart a b g hgeneric) = Set.range _
    rw [(globalKernelOriginChart_isPullback a b g hgeneric).isoPullback_hom_fst]
  rw [he, Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_pullbackFst]

end VasiuICM.DeuringThreeCandidate
#print axioms VasiuICM.DeuringThreeCandidate.globalExtension_origin_readback
#print axioms VasiuICM.DeuringThreeCandidate.globalKernelOriginChart_isPullback
#print axioms VasiuICM.DeuringThreeCandidate.globalKernelOriginChart_opensRange
