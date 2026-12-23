import RequestProject.Vasiu.WeierstrassCubicTriplingZeroFibreAffine
import RequestProject.Vasiu.WeierstrassCubicTriplingInfinityPullback
import RequestProject.Vasiu.WeierstrassCubicTriplingZeroQuotient
import RequestProject.Vasiu.WeierstrassCubicTriplingZeroSupport

/-! # The actual scheme zero fibre on its two source charts

The checked target-Y squares identify the two-coordinate quotient rings with
actual pullbacks of the global projective morphism against its zero section.
Both projection maps are retained; the coefficient ring is unchanged.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic.Tripling
open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization WeierstrassCubicYChart
universe u
variable {A S : Type u} [CommRing A] [CommRing S] (a1 a3 : A)

instance zeroTargetYι_isOpenImmersion : IsOpenImmersion (zeroTargetYι a1 a3) := by
  unfold zeroTargetYι
  let e := Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso (R := YChartRing (curve a1 a3))
    (S := YAffineRing (curve a1 a3)) (yChartRingEquiv (curve a1 a3))).op
  change IsOpenImmersion (e.hom ≫ _)
  infer_instance

/-- The target augmentation is exactly the existing projective zero section. -/
theorem zeroSection_eq_targetY :
    zeroSection (curve a1 a3) =
      Spec.map (CommRingCat.ofHom (yAugmentation (curve a1 a3))) ≫ zeroTargetYι a1 a3 := by
  rw [zeroSection_eq_yAway, zeroAway_y, zeroTargetYι, ← Category.assoc, ← Spec.map_comp]
  rfl

variable (θ : YAffineRing (curve a1 a3) →+* S)

/-- The same displayed quotient is a pullback in the original projective curve. -/
theorem targetZeroProjective_isPullback :
    IsPullback (Spec.map (CommRingCat.ofHom (targetZeroPullbackQuotient a1 a3 θ)))
      (Spec.map (CommRingCat.ofHom (targetZeroPullbackBase a1 a3 θ)))
      (Spec.map (CommRingCat.ofHom θ) ≫ zeroTargetYι a1 a3)
      (zeroSection (curve a1 a3)) := by
  rw [zeroSection_eq_targetY]
  let h := isPullback_SpecMap_of_isPushout _ _ _ _ (targetZeroPullback_isPushout a1 a3 θ)
  exact IsPullback.of_isLimit (PullbackCone.isLimitOfCompMono _ _
    (zeroTargetYι a1 a3) h.cone h.isLimit)

def targetZeroProjectivePullbackIso :
    Spec (CommRingCat.of (TargetZeroPullbackRing a1 a3 θ)) ≅
      pullback (Spec.map (CommRingCat.ofHom θ) ≫ zeroTargetYι a1 a3)
        (zeroSection (curve a1 a3)) :=
  (targetZeroProjective_isPullback a1 a3 θ).isoPullback

@[reassoc] theorem targetZeroProjectivePullbackIso_over :
    (targetZeroProjectivePullbackIso a1 a3 θ).hom ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (targetZeroPullbackBase a1 a3 θ)) :=
  IsPullback.isoPullback_hom_snd _

variable (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3)))

theorem targetZeroIdeal_map_affine :
    (targetZeroIdeal a1 a3).map (zeroTargetYPullback a1 a3) =
      Ideal.span {zeroAffineU a1 a3, zeroAffineV a1 a3} := by
  simp only [targetZeroIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
    zeroTargetYPullback_u, zeroTargetYPullback_v]

theorem targetZeroIdeal_map_infinity :
    (targetZeroIdeal a1 a3).map (infinityTargetYPullback a1 a3) = zeroYIdeal a1 a3 := by
  simp only [targetZeroIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
    infinityTargetYPullback_u, infinityTargetYPullback_v, zeroYIdeal]

/-- The actual affine zero component, before the rational polynomial comparison. -/
def zeroAffineFibreIso :
    Spec (CommRingCat.of (AffineDivisionRing a1 a3)) ≅
      pullback (zeroSourceι a1 a3 ≫ projectiveTripling a1 a3 hΔ)
        (zeroSection (curve a1 a3)) :=
  Scheme.Spec.mapIso ((Ideal.quotEquivOfEq (targetZeroIdeal_map_affine a1 a3)).trans
      (zeroAffineQuotientEquiv a1 a3 hΔ)).toCommRingCatIso.op ≪≫
    targetZeroProjectivePullbackIso a1 a3 (zeroTargetYPullback a1 a3) ≪≫
    pullback.congrHom (zeroSourceι_projectiveTripling a1 a3 hΔ).symm rfl

/-- The actual Y-source zero-fibre ring, including its infinity multiplicity. -/
def zeroInfinityChartFibreIso :
    Spec (CommRingCat.of (TriplingZeroYRing a1 a3)) ≅
      pullback (infinityChartι a1 a3 ≫ projectiveTripling a1 a3 hΔ)
        (zeroSection (curve a1 a3)) :=
  Scheme.Spec.mapIso (Ideal.quotEquivOfEq (targetZeroIdeal_map_infinity a1 a3)).toCommRingCatIso.op ≪≫
    targetZeroProjectivePullbackIso a1 a3 (infinityTargetYPullback a1 a3) ≪≫
    pullback.congrHom (infinityChartι_projectiveTripling a1 a3 hΔ).symm rfl

/-- The Y-fibre isomorphism retains the actual quotient followed by its source chart. -/
@[reassoc] theorem zeroInfinityChartFibreIso_fst :
    (zeroInfinityChartFibreIso a1 a3 hΔ).hom ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (zeroYQuotient a1 a3)) := by
  simp only [zeroInfinityChartFibreIso, Iso.trans_hom, Category.assoc,
    pullback.congrHom_hom, pullback.map, pullback.lift_fst, Category.comp_id,
    targetZeroProjectivePullbackIso, IsPullback.isoPullback_hom_fst]
  change Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq
    (targetZeroIdeal_map_infinity a1 a3)).toRingHom) ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  rfl

/-- Its base projection is the genuine pulled-back target coefficient map. -/
@[reassoc] theorem zeroInfinityChartFibreIso_over :
    (zeroInfinityChartFibreIso a1 a3 hΔ).hom ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom ((zeroYQuotient a1 a3).comp
        ((infinityTargetYPullback a1 a3).comp
          ((algebraMap A (YAffineRing (curve a1 a3)) : A →+* YAffineRing (curve a1 a3)))))) := by
  simp only [zeroInfinityChartFibreIso, Iso.trans_hom, Category.assoc,
    pullback.congrHom_hom, pullback.map, pullback.lift_snd, Category.comp_id,
    targetZeroProjectivePullbackIso_over]
  change Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq
    (targetZeroIdeal_map_infinity a1 a3)).toRingHom) ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  rfl

end VasiuICM.WeierstrassCubic.Tripling
#print axioms VasiuICM.WeierstrassCubic.Tripling.zeroAffineFibreIso
#print axioms VasiuICM.WeierstrassCubic.Tripling.zeroInfinityChartFibreIso
#print axioms VasiuICM.WeierstrassCubic.Tripling.zeroInfinityChartFibreIso_over
