import RequestProject.Vasiu.WeierstrassCubicTriplingMarkedAffineMaps
import Mathlib.AlgebraicGeometry.Pullbacks

/-! # The actual affine marked fibre is the monic degree-nine algebra

The universal map is determined by the original source X coordinate. The
existing linear Omega equation recovers Y, and localization extensionality
then proves the pushout property for the actual tripling substitution.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic.Tripling
open AlgebraicGeometry CategoryTheory Limits Polynomial TripleFormula
universe u
variable {A : Type u} [CommRing A] (a1 a3 p q : A)
variable (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3)))
variable (hP : q ^ 2 + a1 * p * q + a3 * q = p ^ 3)
variable (hD : IsUnit (2 * q + a1 * p + a3))
variable {R : Type u} [CommRing R]
variable (f : TriplingAffineDomain a1 a3 →+* R) (g : A →+* R)
variable (hw : f.comp (triplingAffinePullback a1 a3) =
  g.comp (markedTargetEval a1 a3 p q hP))

include hΔ hw in
private theorem cocone_base (a : A) :
    f (algebraMap A (TriplingAffineDomain a1 a3) a) = g a := by
  have h := DFunLike.congr_fun hw (algebraMap A (AffineCoordinateRing (curve a1 a3)) a)
  simpa only [RingHom.comp_apply, triplingAffinePullback_base a1 a3 hΔ,
    markedTargetEval_base] using h

private def coconeX : R := f (algebraMap (AffineCoordinateRing (curve a1 a3))
  (TriplingAffineDomain a1 a3) (affineX (curve a1 a3)))
private def coconeY : R := f (algebraMap (AffineCoordinateRing (curve a1 a3))
  (TriplingAffineDomain a1 a3) (affineY (curve a1 a3)))

include hΔ hw in
private theorem cocone_coeff (a : A) :
    (f.comp (algebraMap (AffineCoordinateRing (curve a1 a3))
      (TriplingAffineDomain a1 a3)))
        (algebraMap A (AffineCoordinateRing (curve a1 a3)) a) = g a := by
  rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
  exact cocone_base a1 a3 p q hΔ hP f g hw a

include hΔ hw in
private theorem cocone_psi :
    f (algebraMap (AffineCoordinateRing (curve a1 a3)) (TriplingAffineDomain a1 a3)
      (affineTriplingPsi a1 a3)) = psi3 (g a1) (g a3) (coconeX a1 a3 f) := by
  change (f.comp (algebraMap _ _)) (affineTriplingPsi a1 a3) = _
  change (f.comp (algebraMap _ _))
    (psi3 (algebraMap A (AffineCoordinateRing (curve a1 a3)) a1)
      (algebraMap A (AffineCoordinateRing (curve a1 a3)) a3) (affineX (curve a1 a3))) = _
  rw [map_psi3, cocone_coeff a1 a3 p q hΔ hP f g hw,
    cocone_coeff a1 a3 p q hΔ hP f g hw]
  rfl

include hΔ hw in
private theorem cocone_N :
    f (algebraMap (AffineCoordinateRing (curve a1 a3)) (TriplingAffineDomain a1 a3)
      (affineTriplingN a1 a3)) = npoly (g a1) (g a3) (coconeX a1 a3 f) := by
  change (f.comp (algebraMap _ _)) (affineTriplingN a1 a3) = _
  rw [affineTriplingN, map_npoly, cocone_coeff a1 a3 p q hΔ hP f g hw,
    cocone_coeff a1 a3 p q hΔ hP f g hw]
  rfl

include hΔ hw in
private theorem cocone_Omega :
    f (algebraMap (AffineCoordinateRing (curve a1 a3)) (TriplingAffineDomain a1 a3)
      (affineTriplingOmega a1 a3)) =
        omegaPoly (g a1) (g a3) (coconeX a1 a3 f) (coconeY a1 a3 f) := by
  change (f.comp (algebraMap _ _)) (affineTriplingOmega a1 a3) = _
  rw [affineTriplingOmega, map_omegaPoly, cocone_coeff a1 a3 p q hΔ hP f g hw,
    cocone_coeff a1 a3 p q hΔ hP f g hw]
  rfl

include hΔ hw in
private theorem cocone_inverse :
    psi3 (g a1) (g a3) (coconeX a1 a3 f) * f (inversePsi a1 a3) = 1 := by
  have h := congrArg f (psi_mul_inversePsi a1 a3)
  simpa only [map_mul, map_one, cocone_psi a1 a3 p q hΔ hP f g hw] using! h

include hΔ hw in
private theorem cocone_X_equation :
    npoly (g a1) (g a3) (coconeX a1 a3 f) =
      g p * psi3 (g a1) (g a3) (coconeX a1 a3 f) ^ 2 := by
  have h := DFunLike.congr_fun hw (affineX (curve a1 a3))
  simp only [RingHom.comp_apply, triplingAffinePullback_x, map_mul, map_pow,
    markedTargetEval_x, cocone_N a1 a3 p q hΔ hP f g hw] at h
  calc
    _ = npoly (g a1) (g a3) (coconeX a1 a3 f) *
        (psi3 (g a1) (g a3) (coconeX a1 a3 f) * f (inversePsi a1 a3)) ^ 2 := by
      rw [cocone_inverse a1 a3 p q hΔ hP f g hw, one_pow, mul_one]
    _ = (npoly (g a1) (g a3) (coconeX a1 a3 f) * f (inversePsi a1 a3) ^ 2) *
        psi3 (g a1) (g a3) (coconeX a1 a3 f) ^ 2 := by ring
    _ = _ := by rw [h]

include hΔ hw in
private theorem cocone_Y_equation :
    omegaPoly (g a1) (g a3) (coconeX a1 a3 f) (coconeY a1 a3 f) =
      g q * psi3 (g a1) (g a3) (coconeX a1 a3 f) ^ 3 := by
  have h := DFunLike.congr_fun hw (affineY (curve a1 a3))
  simp only [RingHom.comp_apply, triplingAffinePullback_y, map_mul, map_pow,
    markedTargetEval_y, cocone_Omega a1 a3 p q hΔ hP f g hw] at h
  calc
    _ = omegaPoly (g a1) (g a3) (coconeX a1 a3 f) (coconeY a1 a3 f) *
        (psi3 (g a1) (g a3) (coconeX a1 a3 f) * f (inversePsi a1 a3)) ^ 3 := by
      rw [cocone_inverse a1 a3 p q hΔ hP f g hw, one_pow, mul_one]
    _ = (omegaPoly (g a1) (g a3) (coconeX a1 a3 f) (coconeY a1 a3 f) *
        f (inversePsi a1 a3) ^ 3) * psi3 (g a1) (g a3) (coconeX a1 a3 f) ^ 3 := by ring
    _ = _ := by rw [h]

/-- The unique candidate uses the actual source X coordinate. -/
def markedFibreDesc : AffineMarkedFibreRing a1 a3 p →+* R :=
  AdjoinRoot.lift g (coconeX a1 a3 f) (by
    simpa only [fibreXPolynomial, npoly, psi3, Polynomial.eval₂_sub,
      Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_ofNat, sub_eq_zero]
      using cocone_X_equation a1 a3 p q hΔ hP f g hw)

@[simp] theorem markedFibreDesc_base (a : A) :
    markedFibreDesc a1 a3 p q hΔ hP f g hw
      (algebraMap A (AffineMarkedFibreRing a1 a3 p) a) = g a := AdjoinRoot.lift_of _

@[simp] theorem markedFibreDesc_root :
    markedFibreDesc a1 a3 p q hΔ hP f g hw (fibreRoot a1 a3 p) = coconeX a1 a3 f :=
  AdjoinRoot.lift_root _

/-- The second coordinate is forced by the actual unit linear Omega coefficient. -/
theorem markedFibreDesc_y :
    markedFibreDesc a1 a3 p q hΔ hP f g hw (fibreY a1 a3 p q hΔ hP hD) =
      coconeY a1 a3 f := by
  let d := markedFibreDesc a1 a3 p q hΔ hP f g hw
  have hd : omegaPoly (g a1) (g a3) (coconeX a1 a3 f)
      (d (fibreY a1 a3 p q hΔ hP hD)) =
        g q * psi3 (g a1) (g a3) (coconeX a1 a3 f) ^ 3 := by
    have h := congrArg d (fibreY_omega a1 a3 p q hΔ hP hD)
    simpa only [d, map_omegaPoly, map_psi3, map_mul, map_pow,
      markedFibreDesc_base, markedFibreDesc_root] using h
  have hK : IsUnit (omegaYCoefficient (g a1) (g a3) (coconeX a1 a3 f)) := by
    have h := (fibreRoot_K_isUnit a1 a3 p q hΔ hP hD).map d
    simpa only [d, omegaYCoefficient, map_sub, map_add, map_neg, map_mul, map_pow,
      map_ofNat, markedFibreDesc_base, markedFibreDesc_root] using h
  apply hK.mul_left_cancel
  have he := hd.trans (cocone_Y_equation a1 a3 p q hΔ hP f g hw).symm
  simpa only [omega_linear, add_left_inj] using! he

/-- The universal map commutes with the entire original source localization. -/
theorem markedFibreDesc_source :
    (markedFibreDesc a1 a3 p q hΔ hP f g hw).comp
      (fibreLocalizedEvaluation a1 a3 p q hΔ hP hD) = f := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (affineTriplingPsi a1 a3))
  apply affineCoordinateRing_hom_ext a1 a3
  · ext a
    simp only [RingHom.comp_apply, fibreLocalizedEvaluation_source,
      fibreAffineEvaluation_base, markedFibreDesc_base]
    rw [← IsScalarTower.algebraMap_apply]
    exact (cocone_base a1 a3 p q hΔ hP f g hw a).symm
  · simp only [RingHom.comp_apply, fibreLocalizedEvaluation_source,
      fibreAffineEvaluation_x, markedFibreDesc_root]
    rfl
  · simp only [RingHom.comp_apply, fibreLocalizedEvaluation_source,
      fibreAffineEvaluation_y, markedFibreDesc_y]
    rfl

/-- The displayed maps, not a chosen rank-nine isomorphism, form a pushout. -/
theorem markedFibre_isPushout :
    IsPushout (CommRingCat.ofHom (triplingAffinePullback a1 a3))
      (CommRingCat.ofHom (markedTargetEval a1 a3 p q hP))
      (CommRingCat.ofHom (fibreLocalizedEvaluation a1 a3 p q hΔ hP hD))
      (CommRingCat.ofHom (algebraMap A (AffineMarkedFibreRing a1 a3 p))) := by
  let w : CommRingCat.ofHom (triplingAffinePullback a1 a3) ≫
      CommRingCat.ofHom (fibreLocalizedEvaluation a1 a3 p q hΔ hP hD) =
      CommRingCat.ofHom (markedTargetEval a1 a3 p q hP) ≫
        CommRingCat.ofHom (algebraMap A (AffineMarkedFibreRing a1 a3 p)) :=
    CommRingCat.hom_ext (fibreLocalizedEvaluation_condition a1 a3 p q hΔ hP hD)
  apply IsPushout.of_isColimit (c := PushoutCocone.mk _ _ w)
  apply PushoutCocone.isColimitAux'
  intro s
  have hw := congrArg CommRingCat.Hom.hom s.condition
  let d := markedFibreDesc a1 a3 p q hΔ hP s.inl.hom s.inr.hom hw
  refine ⟨CommRingCat.ofHom d, ?_, ?_, ?_⟩
  · exact CommRingCat.hom_ext (markedFibreDesc_source a1 a3 p q hΔ hP hD _ _ hw)
  · ext a
    exact markedFibreDesc_base a1 a3 p q hΔ hP _ _ hw a
  · intro k hleft hright
    apply CommRingCat.hom_ext
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro a
      have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hright) a
      change k.hom (algebraMap A (AffineMarkedFibreRing a1 a3 p) a) = s.inr a at h
      change k.hom (algebraMap A (AffineMarkedFibreRing a1 a3 p) a) =
        d (algebraMap A (AffineMarkedFibreRing a1 a3 p) a)
      simpa only [d, markedFibreDesc_base] using! h
    · have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hleft)
        (algebraMap (AffineCoordinateRing (curve a1 a3)) (TriplingAffineDomain a1 a3)
          (affineX (curve a1 a3)))
      change k.hom (fibreLocalizedEvaluation a1 a3 p q hΔ hP hD
        (algebraMap (AffineCoordinateRing (curve a1 a3)) (TriplingAffineDomain a1 a3)
          (affineX (curve a1 a3)))) = _ at h
      rw [fibreLocalizedEvaluation_source, fibreAffineEvaluation_x] at h
      change k.hom (fibreRoot a1 a3 p) = d (fibreRoot a1 a3 p)
      simpa only [d, markedFibreDesc_root, coconeX] using! h

end VasiuICM.WeierstrassCubic.Tripling
#print axioms VasiuICM.WeierstrassCubic.Tripling.markedFibreDesc_source
#print axioms VasiuICM.WeierstrassCubic.Tripling.markedFibre_isPushout
