import RequestProject.Vasiu.WeierstrassCubicTriplingZeroAugmentation
import RequestProject.Vasiu.WeierstrassCubicTriplingInfinity
import Mathlib.AlgebraicGeometry.Pullbacks

/-! # Actual affine pullbacks against the target zero section

For a ring map out of the constructed target Y-chart, the pullback against
its actual zero augmentation is the quotient by the images of both zero
coordinates. The isomorphism retains the projection to the coefficient base.
This is a scheme pullback universal-property proof, without a group object.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic.Tripling
open AlgebraicGeometry CategoryTheory Limits WeierstrassCubicYChart
universe u
variable {A S : Type u} [CommRing A] [CommRing S] (a1 a3 : A)
variable (θ : YAffineRing (curve a1 a3) →+* S)

abbrev TargetZeroPullbackRing := S ⧸ (targetZeroIdeal a1 a3).map θ

def targetZeroPullbackQuotient : S →+* TargetZeroPullbackRing a1 a3 θ :=
  Ideal.Quotient.mk ((targetZeroIdeal a1 a3).map θ)

def targetZeroPullbackBase : A →+* TargetZeroPullbackRing a1 a3 θ :=
  (targetZeroPullbackQuotient a1 a3 θ).comp
    (θ.comp ((algebraMap A (YAffineRing (curve a1 a3)) : A →+* YAffineRing (curve a1 a3))))

/-- The square uses the actual coefficient section of the target augmentation. -/
theorem targetZeroPullback_condition :
    (targetZeroPullbackQuotient a1 a3 θ).comp θ =
      (targetZeroPullbackBase a1 a3 θ).comp (yAugmentation (curve a1 a3)) := by
  apply triplingY_ringHom_ext a1 a3
  · ext a
    change _ = targetZeroPullbackBase a1 a3 θ
      (yAugmentation (curve a1 a3) ((algebraMap A (YAffineRing (curve a1 a3)) : A →+* YAffineRing (curve a1 a3)) a))
    rw [yAugmentation_base]
    rfl
  · change targetZeroPullbackQuotient a1 a3 θ (θ (affineU _)) =
      targetZeroPullbackBase a1 a3 θ (yAugmentation (curve a1 a3) (affineU _))
    rw [yAugmentation_affineU, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_map_of_mem θ (Ideal.subset_span (Set.mem_insert _ _)))
  · change targetZeroPullbackQuotient a1 a3 θ (θ (affineV _)) =
      targetZeroPullbackBase a1 a3 θ (yAugmentation (curve a1 a3) (affineV _))
    rw [yAugmentation_affineV, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_map_of_mem θ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))

/-- The actual two-coordinate quotient satisfies the ring pushout property. -/
theorem targetZeroPullback_isPushout :
    IsPushout (CommRingCat.ofHom θ)
      (CommRingCat.ofHom (yAugmentation (curve a1 a3)))
      (CommRingCat.ofHom (targetZeroPullbackQuotient a1 a3 θ))
      (CommRingCat.ofHom (targetZeroPullbackBase a1 a3 θ)) := by
  let w : CommRingCat.ofHom θ ≫ CommRingCat.ofHom (targetZeroPullbackQuotient a1 a3 θ) =
      CommRingCat.ofHom (yAugmentation (curve a1 a3)) ≫
        CommRingCat.ofHom (targetZeroPullbackBase a1 a3 θ) :=
    CommRingCat.hom_ext (targetZeroPullback_condition a1 a3 θ)
  apply IsPushout.of_isColimit (c := PushoutCocone.mk _ _ w)
  apply PushoutCocone.isColimitAux'
  intro s
  have hker : (targetZeroIdeal a1 a3).map θ ≤ RingHom.ker s.inl.hom := by
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    have hb0 : yAugmentation (curve a1 a3) b = 0 := by
      rw [targetZeroIdeal_eq_ker] at hb
      exact hb
    have hw := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition) b
    change s.inl (θ b) = s.inr (yAugmentation (curve a1 a3) b) at hw
    change s.inl (θ b) = 0
    rw [hw, hb0, map_zero]
  let d : TargetZeroPullbackRing a1 a3 θ →+* s.pt :=
    Ideal.Quotient.lift _ s.inl.hom (fun _ hb => hker hb)
  refine ⟨CommRingCat.ofHom d, ?_, ?_, ?_⟩
  · ext b
    rfl
  · ext a
    change s.inl (θ ((algebraMap A (YAffineRing (curve a1 a3)) : A →+* YAffineRing (curve a1 a3)) a)) = s.inr a
    have hw := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition)
      ((algebraMap A (YAffineRing (curve a1 a3)) : A →+* YAffineRing (curve a1 a3)) a)
    change s.inl (θ ((algebraMap A (YAffineRing (curve a1 a3)) : A →+* YAffineRing (curve a1 a3)) a)) =
      s.inr (yAugmentation (curve a1 a3) ((algebraMap A (YAffineRing (curve a1 a3)) : A →+* YAffineRing (curve a1 a3)) a)) at hw
    rwa [yAugmentation_base] at hw
  · intro h hleft _
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    exact congrArg CommRingCat.Hom.hom hleft

/-- The Spec of the displayed quotient is the actual fibre product. -/
def targetZeroPullbackIso :
    Spec (CommRingCat.of (TargetZeroPullbackRing a1 a3 θ)) ≅
      pullback (Spec.map (CommRingCat.ofHom θ))
        (Spec.map (CommRingCat.ofHom (yAugmentation (curve a1 a3)))) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _ (targetZeroPullback_isPushout a1 a3 θ)).isoPullback

@[reassoc] theorem targetZeroPullbackIso_fst :
    (targetZeroPullbackIso a1 a3 θ).hom ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (targetZeroPullbackQuotient a1 a3 θ)) :=
  IsPullback.isoPullback_hom_fst _

@[reassoc] theorem targetZeroPullbackIso_over :
    (targetZeroPullbackIso a1 a3 θ).hom ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (targetZeroPullbackBase a1 a3 θ)) :=
  IsPullback.isoPullback_hom_snd _

end VasiuICM.WeierstrassCubic.Tripling
#print axioms VasiuICM.WeierstrassCubic.Tripling.targetZeroPullbackIso
#print axioms VasiuICM.WeierstrassCubic.Tripling.targetZeroPullbackIso_over
