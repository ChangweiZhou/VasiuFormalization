import RequestProject.Vasiu.NativeYOriginPullbackQuotient
import RequestProject.Vasiu.DeuringThreeOriginKernelQuotient

/-! The literal local quotient is the actual pullback of the constructed
origin-neighborhood map against the independently defined target origin. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic WeierstrassCubicYChart
variable {K : Type u} [Field K] (a b : K) [(sourceCurve a b).IsElliptic]

theorem originKernelIdeal_eq_mapped :
    (nativeYOriginIdeal (targetCurve a b)).map (localizedOriginMap a b).toRingHom =
      originKernelIdeal a b := by
  rw [nativeYOriginIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  change Ideal.span ({localizedOriginMap a b (affineU (targetCurve a b)),
      localizedOriginMap a b (affineV (targetCurve a b))} : Set (LocalizedOrigin a b)) = _
  rw [localizedOriginMap_U, localizedOriginMap_V]
  exact localizedOrigin_kernel_coordinate_ideal a b

def originKernelPullbackIso :
    Spec (CommRingCat.of (OriginKernelQuotient a b)) ≅
      pullback (originNeighborhoodMap a b) (yOriginSection (targetCurve a b)) :=
  Scheme.Spec.mapIso (Ideal.quotEquivOfEq (originKernelIdeal_eq_mapped a b)).toCommRingCatIso.op ≪≫
    nativeYOriginProjectivePullbackIso (targetCurve a b) (localizedOriginMap a b).toRingHom

@[reassoc] theorem originKernelPullbackIso_fst :
    (originKernelPullbackIso a b).hom ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (originKernelQuotientMap a b)) := by
  dsimp only [originNeighborhoodMap]
  simp only [originKernelPullbackIso, Iso.trans_hom, Category.assoc,
    nativeYOriginProjectivePullbackIso_fst]
  change Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq
      (originKernelIdeal_eq_mapped a b)).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (nativeYOriginPullbackQuotient
      (targetCurve a b) (localizedOriginMap a b).toRingHom)) = _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext r
  rfl

@[reassoc] theorem originKernelPullbackIso_over :
    (originKernelPullbackIso a b).hom ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (originKernelBase a b)) := by
  dsimp only [originNeighborhoodMap]
  simp only [originKernelPullbackIso, Iso.trans_hom, Category.assoc,
    nativeYOriginProjectivePullbackIso_over]
  change Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq
      (originKernelIdeal_eq_mapped a b)).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (nativeYOriginPullbackBase
      (targetCurve a b) (localizedOriginMap a b).toRingHom)) = _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change Ideal.quotEquivOfEq (originKernelIdeal_eq_mapped a b)
      (nativeYOriginPullbackQuotient (targetCurve a b) (localizedOriginMap a b).toRingHom
        (localizedOriginMap a b ((algebraMap K (YAffineRing (targetCurve a b)) : K →+* YAffineRing (targetCurve a b)) r))) =
    originKernelQuotientMap a b (originLocalizedBase a b r)
  rw [(localizedOriginMap a b).commutes]
  rfl

end VasiuICM.DeuringThreeCandidate
#print axioms VasiuICM.DeuringThreeCandidate.originKernelIdeal_eq_mapped
#print axioms VasiuICM.DeuringThreeCandidate.originKernelPullbackIso
#print axioms VasiuICM.DeuringThreeCandidate.originKernelPullbackIso_fst
#print axioms VasiuICM.DeuringThreeCandidate.originKernelPullbackIso_over
