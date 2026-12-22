import RequestProject.Vasiu.WeierstrassCubicOriginIdeal
import RequestProject.Vasiu.WeierstrassCubicOriginSectionComparison
import Mathlib.AlgebraicGeometry.Pullbacks

/-! The actual native Y-origin pullback for an arbitrary Weierstrass cubic.
This adapts the checked quotient-pushout argument used for the tripling
charts, but uses the literal arbitrary target W and its actual origin map. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.WeierstrassCubic
open WeierstrassCubicYChart
variable {A S : Type u} [CommRing A] [CommRing S]
  (W : WeierstrassCurve A) (θ : YAffineRing W →+* S)

def nativeYOriginIdeal : Ideal (YAffineRing W) := Ideal.span {affineU W, affineV W}

theorem nativeYOriginIdeal_eq_ker : nativeYOriginIdeal W = RingHom.ker (yOriginRingHom W) := by
  rw [yOriginRingHom_eq_yAugmentation, yAugmentation_ker]
  rfl

abbrev NativeYOriginPullbackRing := S ⧸ (nativeYOriginIdeal W).map θ

def nativeYOriginPullbackQuotient : S →+* NativeYOriginPullbackRing W θ :=
  Ideal.Quotient.mk ((nativeYOriginIdeal W).map θ)

def nativeYOriginPullbackBase : A →+* NativeYOriginPullbackRing W θ :=
  (nativeYOriginPullbackQuotient W θ).comp (θ.comp ((algebraMap A (YAffineRing W) : A →+* YAffineRing W)))

theorem nativeYOriginPullback_condition :
    (nativeYOriginPullbackQuotient W θ).comp θ =
      (nativeYOriginPullbackBase W θ).comp (yOriginRingHom W) := by
  have hu : ((nativeYOriginPullbackQuotient W θ).comp θ) (affineU W) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_map_of_mem θ (Ideal.subset_span (by simp [nativeYOriginIdeal])))
  have hv : ((nativeYOriginPullbackQuotient W θ).comp θ) (affineV W) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_map_of_mem θ (Ideal.subset_span (by simp [nativeYOriginIdeal])))
  have h := yMap_factor_augmentation W ((nativeYOriginPullbackQuotient W θ).comp θ) hu hv
  rw [← yOriginRingHom_eq_yAugmentation] at h
  exact h.symm

theorem nativeYOriginPullback_isPushout :
    IsPushout (CommRingCat.ofHom θ) (CommRingCat.ofHom (yOriginRingHom W))
      (CommRingCat.ofHom (nativeYOriginPullbackQuotient W θ))
      (CommRingCat.ofHom (nativeYOriginPullbackBase W θ)) := by
  let w : CommRingCat.ofHom θ ≫ CommRingCat.ofHom (nativeYOriginPullbackQuotient W θ) =
      CommRingCat.ofHom (yOriginRingHom W) ≫ CommRingCat.ofHom (nativeYOriginPullbackBase W θ) :=
    CommRingCat.hom_ext (nativeYOriginPullback_condition W θ)
  apply IsPushout.of_isColimit (c := PushoutCocone.mk _ _ w)
  apply PushoutCocone.isColimitAux'
  intro s
  have hker : (nativeYOriginIdeal W).map θ ≤ RingHom.ker s.inl.hom := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    have hr0 : yOriginRingHom W r = 0 := by
      rw [nativeYOriginIdeal_eq_ker] at hr
      exact hr
    have hw := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition) r
    change s.inl (θ r) = s.inr (yOriginRingHom W r) at hw
    change s.inl (θ r) = 0
    rw [hw, hr0, map_zero]
  let d : NativeYOriginPullbackRing W θ →+* s.pt :=
    Ideal.Quotient.lift _ s.inl.hom (fun _ hr => hker hr)
  refine ⟨CommRingCat.ofHom d, ?_, ?_, ?_⟩
  · ext r
    rfl
  · ext a
    change s.inl (θ ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a)) = s.inr a
    have hw := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition)
      ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a)
    change s.inl (θ ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a)) =
      s.inr (yOriginRingHom W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a)) at hw
    rwa [yOriginRingHom_base] at hw
  · intro h hleft _
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    exact congrArg CommRingCat.Hom.hom hleft

theorem nativeYOriginProjective_isPullback :
    IsPullback (Spec.map (CommRingCat.ofHom (nativeYOriginPullbackQuotient W θ)))
      (Spec.map (CommRingCat.ofHom (nativeYOriginPullbackBase W θ)))
      (Spec.map (CommRingCat.ofHom θ) ≫ inputYChartInclusion W) (yOriginSection W) := by
  change IsPullback _ _ _
    (Spec.map (CommRingCat.ofHom (yOriginRingHom W)) ≫ inputYChartInclusion W)
  let h := isPullback_SpecMap_of_isPushout _ _ _ _ (nativeYOriginPullback_isPushout W θ)
  exact IsPullback.of_isLimit (PullbackCone.isLimitOfCompMono _ _
    (inputYChartInclusion W) h.cone h.isLimit)

def nativeYOriginProjectivePullbackIso :
    Spec (CommRingCat.of (NativeYOriginPullbackRing W θ)) ≅
      pullback (Spec.map (CommRingCat.ofHom θ) ≫ inputYChartInclusion W) (yOriginSection W) :=
  (nativeYOriginProjective_isPullback W θ).isoPullback

@[reassoc] theorem nativeYOriginProjectivePullbackIso_fst :
    (nativeYOriginProjectivePullbackIso W θ).hom ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (nativeYOriginPullbackQuotient W θ)) :=
  IsPullback.isoPullback_hom_fst _

@[reassoc] theorem nativeYOriginProjectivePullbackIso_over :
    (nativeYOriginProjectivePullbackIso W θ).hom ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (nativeYOriginPullbackBase W θ)) :=
  IsPullback.isoPullback_hom_snd _

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeYOriginPullback_isPushout
#print axioms VasiuICM.WeierstrassCubic.nativeYOriginProjectivePullbackIso
#print axioms VasiuICM.WeierstrassCubic.nativeYOriginProjectivePullbackIso_fst
#print axioms VasiuICM.WeierstrassCubic.nativeYOriginProjectivePullbackIso_over
