import RequestProject.Vasiu.WeierstrassCubicTriplingAffineSupport
import RequestProject.Vasiu.WeierstrassCubicTriplingFibreUnivariate

/-! # The actual maps for a marked affine tripling fibre

The target point and the degree-nine fibre coordinates give explicit quotient
and localization maps. Their coefficient equations refer to the original
base ring. These are the maps used in the scheme pullback comparison.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic.Tripling
open AlgebraicGeometry CategoryTheory Polynomial TripleFormula
universe u
variable {A : Type u} [CommRing A] (a1 a3 p q : A)
variable (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3)))
variable (hP : q ^ 2 + a1 * p * q + a3 * q = p ^ 3)
variable (hD : IsUnit (2 * q + a1 * p + a3))

/-- The actual affine marking, through the existing Weierstrass quotient. -/
def markedTargetEval : AffineCoordinateRing (curve a1 a3) →+* A :=
  Ideal.Quotient.lift _ (Polynomial.evalEvalRingHom p q) (by
    have hle : affineIdeal (curve a1 a3) ≤ RingHom.ker (Polynomial.evalEvalRingHom p q) := by
      rw [affineIdeal, Ideal.span_le]
      rintro b hb
      rcases Set.mem_singleton_iff.mp hb with rfl
      change (curve a1 a3).toAffine.Equation p q
      rw [WeierstrassCurve.Affine.equation_iff]
      simpa [curve] using! hP
    exact fun _ hb => hle hb)

@[simp] theorem markedTargetEval_base (a : A) :
    markedTargetEval a1 a3 p q hP (algebraMap A (AffineCoordinateRing (curve a1 a3)) a) = a := by
  change Polynomial.evalEvalRingHom p q (C (C a)) = a
  simp

@[simp] theorem markedTargetEval_x : markedTargetEval a1 a3 p q hP (affineX (curve a1 a3)) = p := by
  change Polynomial.evalEvalRingHom p q (C X) = p
  simp

@[simp] theorem markedTargetEval_y : markedTargetEval a1 a3 p q hP (affineY (curve a1 a3)) = q := by
  change Polynomial.evalEvalRingHom p q X = q
  simp

def markedTargetSection : Spec (CommRingCat.of A) ⟶ projectiveScheme (curve a1 a3) :=
  Spec.map (CommRingCat.ofHom (markedTargetEval a1 a3 p q hP)) ≫ triplingTargetZι a1 a3

@[reassoc] theorem triplingTargetZι_over :
    triplingTargetZι a1 a3 ≫ structureMorphism (curve a1 a3) =
      Spec.map (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing (curve a1 a3)))) := by
  rw [triplingTargetZι, Category.assoc, zChartInclusion_over, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext (chartToAffine_base (curve a1 a3))

@[reassoc] theorem triplingAffineSourceι_over :
    triplingAffineSourceι a1 a3 ≫ structureMorphism (curve a1 a3) =
      Spec.map (CommRingCat.ofHom (algebraMap A (TriplingAffineDomain a1 a3))) := by
  rw [triplingAffineSourceι_eq_localization, Category.assoc, triplingTargetZι_over,
    ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact (IsScalarTower.algebraMap_eq A (AffineCoordinateRing (curve a1 a3))
    (TriplingAffineDomain a1 a3)).symm

include hΔ in
/-- The actual affine substitution fixes coefficients, as its proved scheme square requires. -/
theorem triplingAffinePullback_base (a : A) :
    triplingAffinePullback a1 a3 (algebraMap A (AffineCoordinateRing (curve a1 a3)) a) =
      algebraMap A (TriplingAffineDomain a1 a3) a := by
  have hsq : triplingAffineSourceι a1 a3 ≫ projectiveTripling a1 a3 hΔ =
      Spec.map (CommRingCat.ofHom (triplingAffinePullback a1 a3)) ≫ triplingTargetZι a1 a3 :=
    triplingAffineSourceι_projectiveTripling a1 a3 hΔ
  have h : Spec.map (CommRingCat.ofHom (triplingAffinePullback a1 a3)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing (curve a1 a3)))) =
      Spec.map (CommRingCat.ofHom (algebraMap A (TriplingAffineDomain a1 a3))) := by
    rw [← triplingTargetZι_over, ← Category.assoc, ← hsq, Category.assoc,
      projectiveTripling_over, triplingAffineSourceι_over]
  rw [← Spec.map_comp] at h
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) a

/-- The checked source localization is the whole affine inverse-image square. -/
theorem triplingAffine_isPullback :
    IsPullback (Spec.map (CommRingCat.ofHom (triplingAffinePullback a1 a3)))
      (triplingAffineSourceι a1 a3) (triplingTargetZι a1 a3)
      (projectiveTripling a1 a3 hΔ) := by
  apply IsOpenImmersion.isPullback
  · exact triplingAffineSourceι_projectiveTripling a1 a3 hΔ
  · rw [triplingTargetZι_opensRange, projectiveTripling_preimage_zOpen,
      triplingAffineSourceι_opensRange]

/-- Evaluation at the explicit coordinates in the actual monic fibre algebra. -/
def fibreAffineEvaluation : AffineCoordinateRing (curve a1 a3) →+* AffineMarkedFibreRing a1 a3 p :=
  let e := Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (algebraMap A (AffineMarkedFibreRing a1 a3 p)) (fibreRoot a1 a3 p))
    (fibreY a1 a3 p q hΔ hP hD)
  Ideal.Quotient.lift _ e (by
    have hle : affineIdeal (curve a1 a3) ≤ RingHom.ker e := by
      rw [affineIdeal, Ideal.span_le]
      rintro b hb
      rcases Set.mem_singleton_iff.mp hb with rfl
      change e (curve a1 a3).toAffine.polynomial = 0
      simp only [e, WeierstrassCurve.Affine.polynomial, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
        Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X,
        map_zero, zero_mul, add_zero]
      linear_combination fibreY_curve a1 a3 p q hΔ hP hD
    exact fun _ hb => hle hb)

@[simp] theorem fibreAffineEvaluation_base (a : A) :
    fibreAffineEvaluation a1 a3 p q hΔ hP hD
      (algebraMap A (AffineCoordinateRing (curve a1 a3)) a) =
      algebraMap A (AffineMarkedFibreRing a1 a3 p) a := by
  change (Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (algebraMap A (AffineMarkedFibreRing a1 a3 p)) (fibreRoot a1 a3 p))
    (fibreY a1 a3 p q hΔ hP hD)) (C (C a)) = _
  simp

@[simp] theorem fibreAffineEvaluation_x :
    fibreAffineEvaluation a1 a3 p q hΔ hP hD (affineX (curve a1 a3)) = fibreRoot a1 a3 p := by
  change (Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (algebraMap A (AffineMarkedFibreRing a1 a3 p)) (fibreRoot a1 a3 p))
    (fibreY a1 a3 p q hΔ hP hD)) (C X) = _
  simp

@[simp] theorem fibreAffineEvaluation_y :
    fibreAffineEvaluation a1 a3 p q hΔ hP hD (affineY (curve a1 a3)) =
      fibreY a1 a3 p q hΔ hP hD := by
  change (Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (algebraMap A (AffineMarkedFibreRing a1 a3 p)) (fibreRoot a1 a3 p))
    (fibreY a1 a3 p q hΔ hP hD)) X = _
  simp

/-- Ring homomorphisms preserve the actual division-polynomial expression. -/
theorem map_psi3 {B : Type u} [CommRing B] (f : A →+* B) (a1 a3 x : A) :
    f (psi3 a1 a3 x) = psi3 (f a1) (f a3) (f x) := by
  simp only [psi3, map_add, map_mul, map_pow, map_ofNat]

theorem map_npoly {B : Type u} [CommRing B] (f : A →+* B) (a1 a3 x : A) :
    f (npoly a1 a3 x) = npoly (f a1) (f a3) (f x) := by
  simp only [npoly, map_psi3, map_sub, map_add, map_mul, map_pow, map_ofNat]

/-- This is coefficient-polynomial naturality, not a scheme base-change assertion. -/
theorem map_omegaPoly {B : Type u} [CommRing B] (f : A →+* B) (a1 a3 x y : A) :
    f (omegaPoly a1 a3 x y) = omegaPoly (f a1) (f a3) (f x) (f y) := by
  have h1 (b : List Int) : f (ev1 a3 b) = ev1 (f a3) b := by
    rw [ev1, PolyNormalForm.peval_map]
    congr 1
    funext n
    exact map_intCast f n
  have h2 (b : List (List Int)) : f (ev2 a3 a1 b) = ev2 (f a3) (f a1) b := by
    rw [ev2, PolyNormalForm.peval_map]
    congr 1
    funext c
    exact h1 c
  have h3 (b : List (List (List Int))) : f (ev3 a3 a1 x b) = ev3 (f a3) (f a1) (f x) b := by
    rw [ev3, PolyNormalForm.peval_map]
    congr 1
    funext c
    exact h2 c
  rw [omegaPoly, ev4, PolyNormalForm.peval_map]
  congr 1
  funext c
  exact h3 c

theorem fibreAffineEvaluation_psi_isUnit :
    IsUnit (fibreAffineEvaluation a1 a3 p q hΔ hP hD (affineTriplingPsi a1 a3)) := by
  simpa only [affineTriplingPsi, map_psi3,
    fibreAffineEvaluation_base, fibreAffineEvaluation_x] using fibreRoot_psi_isUnit a1 a3 p hΔ

def fibreLocalizedEvaluation : TriplingAffineDomain a1 a3 →+* AffineMarkedFibreRing a1 a3 p :=
  IsLocalization.Away.lift (affineTriplingPsi a1 a3)
    (g := fibreAffineEvaluation a1 a3 p q hΔ hP hD)
    (fibreAffineEvaluation_psi_isUnit a1 a3 p q hΔ hP hD)

@[simp] theorem fibreLocalizedEvaluation_source (b : AffineCoordinateRing (curve a1 a3)) :
    fibreLocalizedEvaluation a1 a3 p q hΔ hP hD
      (algebraMap (AffineCoordinateRing (curve a1 a3)) (TriplingAffineDomain a1 a3) b) =
      fibreAffineEvaluation a1 a3 p q hΔ hP hD b :=
  IsLocalization.Away.lift_eq _ (fibreAffineEvaluation_psi_isUnit a1 a3 p q hΔ hP hD) b

@[simp] theorem fibreLocalizedEvaluation_base (a : A) :
    fibreLocalizedEvaluation a1 a3 p q hΔ hP hD (algebraMap A (TriplingAffineDomain a1 a3) a) =
      algebraMap A (AffineMarkedFibreRing a1 a3 p) a := by
  rw [IsScalarTower.algebraMap_apply A (AffineCoordinateRing (curve a1 a3))
    (TriplingAffineDomain a1 a3), fibreLocalizedEvaluation_source, fibreAffineEvaluation_base]


@[simp] theorem fibreAffineEvaluation_psi :
    fibreAffineEvaluation a1 a3 p q hΔ hP hD (affineTriplingPsi a1 a3) =
      psi3 (algebraMap A (AffineMarkedFibreRing a1 a3 p) a1)
        (algebraMap A (AffineMarkedFibreRing a1 a3 p) a3) (fibreRoot a1 a3 p) := by
  rw [affineTriplingPsi, map_psi3, fibreAffineEvaluation_base, fibreAffineEvaluation_base,
    fibreAffineEvaluation_x]

@[simp] theorem fibreAffineEvaluation_N :
    fibreAffineEvaluation a1 a3 p q hΔ hP hD (affineTriplingN a1 a3) =
      npoly (algebraMap A (AffineMarkedFibreRing a1 a3 p) a1)
        (algebraMap A (AffineMarkedFibreRing a1 a3 p) a3) (fibreRoot a1 a3 p) := by
  rw [affineTriplingN, map_npoly, fibreAffineEvaluation_base, fibreAffineEvaluation_base,
    fibreAffineEvaluation_x]

@[simp] theorem fibreAffineEvaluation_Omega :
    fibreAffineEvaluation a1 a3 p q hΔ hP hD (affineTriplingOmega a1 a3) =
      omegaPoly (algebraMap A (AffineMarkedFibreRing a1 a3 p) a1)
        (algebraMap A (AffineMarkedFibreRing a1 a3 p) a3) (fibreRoot a1 a3 p)
          (fibreY a1 a3 p q hΔ hP hD) := by
  rw [affineTriplingOmega, map_omegaPoly, fibreAffineEvaluation_base, fibreAffineEvaluation_base,
    fibreAffineEvaluation_x, fibreAffineEvaluation_y]

theorem fibreLocalizedEvaluation_inversePsi :
    psi3 (algebraMap A (AffineMarkedFibreRing a1 a3 p) a1)
        (algebraMap A (AffineMarkedFibreRing a1 a3 p) a3) (fibreRoot a1 a3 p) *
      fibreLocalizedEvaluation a1 a3 p q hΔ hP hD (inversePsi a1 a3) = 1 := by
  have h := congrArg (fibreLocalizedEvaluation a1 a3 p q hΔ hP hD) (psi_mul_inversePsi a1 a3)
  simpa only [map_mul, map_one, fibreLocalizedEvaluation_source, fibreAffineEvaluation_psi] using! h

/-- Extensionality at the actual affine Weierstrass generators. -/
theorem affineCoordinateRing_hom_ext {B : Type u} [CommRing B]
    {f g : AffineCoordinateRing (curve a1 a3) →+* B}
    (hc : f.comp (algebraMap A (AffineCoordinateRing (curve a1 a3))) =
      g.comp (algebraMap A (AffineCoordinateRing (curve a1 a3))))
    (hx : f (affineX (curve a1 a3)) = g (affineX (curve a1 a3)))
    (hy : f (affineY (curve a1 a3)) = g (affineY (curve a1 a3))) : f = g := by
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext
    · intro a
      exact DFunLike.congr_fun hc a
    · exact hx
  · exact hy

/-- The actual affine marking square commutes on both coordinates and coefficients. -/
theorem fibreLocalizedEvaluation_condition :
    (fibreLocalizedEvaluation a1 a3 p q hΔ hP hD).comp (triplingAffinePullback a1 a3) =
      (algebraMap A (AffineMarkedFibreRing a1 a3 p)).comp (markedTargetEval a1 a3 p q hP) := by
  apply affineCoordinateRing_hom_ext a1 a3
  · ext a
    change fibreLocalizedEvaluation a1 a3 p q hΔ hP hD
      (triplingAffinePullback a1 a3 (algebraMap A (AffineCoordinateRing (curve a1 a3)) a)) =
        algebraMap A (AffineMarkedFibreRing a1 a3 p)
          (markedTargetEval a1 a3 p q hP (algebraMap A (AffineCoordinateRing (curve a1 a3)) a))
    rw [triplingAffinePullback_base a1 a3 hΔ, fibreLocalizedEvaluation_base, markedTargetEval_base]
  · simp only [RingHom.comp_apply, triplingAffinePullback_x, map_mul, map_pow,
      fibreLocalizedEvaluation_source, fibreAffineEvaluation_N, markedTargetEval_x,
      fibreRoot_equation]
    rw [mul_assoc, ← mul_pow, fibreLocalizedEvaluation_inversePsi, one_pow, mul_one]
  · simp only [RingHom.comp_apply, triplingAffinePullback_y, map_mul, map_pow,
      fibreLocalizedEvaluation_source, fibreAffineEvaluation_Omega, markedTargetEval_y,
      fibreY_omega]
    rw [mul_assoc, ← mul_pow, fibreLocalizedEvaluation_inversePsi, one_pow, mul_one]

end VasiuICM.WeierstrassCubic.Tripling
#print axioms VasiuICM.WeierstrassCubic.Tripling.triplingAffinePullback_base
#print axioms VasiuICM.WeierstrassCubic.Tripling.fibreLocalizedEvaluation
#print axioms VasiuICM.WeierstrassCubic.Tripling.fibreLocalizedEvaluation_base

#print axioms VasiuICM.WeierstrassCubic.Tripling.triplingAffine_isPullback
#print axioms VasiuICM.WeierstrassCubic.Tripling.fibreLocalizedEvaluation_condition
