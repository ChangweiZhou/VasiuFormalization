import RequestProject.Vasiu.WeierstrassCubicOriginPoleNeighborhood

/-! # Actual open neighbourhoods containing the original origin section

The regular parameter ring D(d), and every further principal localization
whose denominator is a unit under the original augmentation, are open
subschemes of the original projective cubic containing its actual origin
section. All factorization maps are constructed from localization lifts.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory WeierstrassCubicYChart
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

def originParameterInclusion :
    Spec (CommRingCat.of (OriginParameterRing W)) ⟶ projectiveScheme W :=
  Spec.map (CommRingCat.ofHom (originParameterMap W)) ≫
    (yChartIso W).inv ≫ (Proj.basicOpen (degree W) (y W)).ι

instance originParameterInclusion_isOpenImmersion :
    IsOpenImmersion (originParameterInclusion W) := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (originParameterMap W))) :=
    IsOpenImmersion.of_isLocalization (originParameterDenominator W)
  unfold originParameterInclusion
  infer_instance

def originParameterOrigin :
    Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (OriginParameterRing W)) :=
  Spec.map (CommRingCat.ofHom (originParameterAugmentation W))

@[reassoc] theorem originParameterOrigin_inclusion :
    originParameterOrigin W ≫ originParameterInclusion W = zeroSection W := by
  have hc : CommRingCat.ofHom (originParameterMap W) ≫
      CommRingCat.ofHom (originParameterAugmentation W) =
        CommRingCat.ofHom (yAugmentation W) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact originParameterAugmentation_map W a
  unfold originParameterOrigin originParameterInclusion zeroSection
  rw [← Category.assoc, ← Spec.map_comp, hc]

abbrev OriginNeighborhoodRing (s : OriginParameterRing W) := Localization.Away s

def originNeighborhoodAugmentation (s : OriginParameterRing W)
    (hs : IsUnit (originParameterAugmentation W s)) :
    OriginNeighborhoodRing W s →+* A := IsLocalization.Away.lift s hs

@[simp] theorem originNeighborhoodAugmentation_map (s : OriginParameterRing W)
    (hs : IsUnit (originParameterAugmentation W s)) (a : OriginParameterRing W) :
    originNeighborhoodAugmentation W s hs
      (algebraMap (OriginParameterRing W) (OriginNeighborhoodRing W s) a) =
      originParameterAugmentation W a := IsLocalization.Away.lift_eq _ _ _

def originNeighborhoodInclusion (s : OriginParameterRing W) :
    Spec (CommRingCat.of (OriginNeighborhoodRing W s)) ⟶ projectiveScheme W :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (OriginParameterRing W) (OriginNeighborhoodRing W s))) ≫
      originParameterInclusion W

instance originNeighborhoodInclusion_isOpenImmersion (s : OriginParameterRing W) :
    IsOpenImmersion (originNeighborhoodInclusion W s) := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (OriginParameterRing W) (OriginNeighborhoodRing W s)))) :=
    IsOpenImmersion.of_isLocalization s
  unfold originNeighborhoodInclusion
  infer_instance

def originNeighborhoodOrigin (s : OriginParameterRing W)
    (hs : IsUnit (originParameterAugmentation W s)) :
    Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (OriginNeighborhoodRing W s)) :=
  Spec.map (CommRingCat.ofHom (originNeighborhoodAugmentation W s hs))

@[reassoc] theorem originNeighborhoodOrigin_inclusion (s : OriginParameterRing W)
    (hs : IsUnit (originParameterAugmentation W s)) :
    originNeighborhoodOrigin W s hs ≫ originNeighborhoodInclusion W s = zeroSection W := by
  have hc : CommRingCat.ofHom
      (algebraMap (OriginParameterRing W) (OriginNeighborhoodRing W s)) ≫
      CommRingCat.ofHom (originNeighborhoodAugmentation W s hs) =
        CommRingCat.ofHom (originParameterAugmentation W) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact originNeighborhoodAugmentation_map W s hs a
  unfold originNeighborhoodOrigin originNeighborhoodInclusion
  rw [← Category.assoc, ← Spec.map_comp, hc]
  exact originParameterOrigin_inclusion W

end VasiuICM.WeierstrassCubic
