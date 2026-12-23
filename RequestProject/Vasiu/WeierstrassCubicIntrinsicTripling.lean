import RequestProject.Vasiu.WeierstrassCubicIntrinsicTriplingGeometry
import RequestProject.Vasiu.WeierstrassCubicTriplingAffineFormula
import RequestProject.Vasiu.WeierstrassCubicOriginSectionComparison

/-! # The explicit degree-nine map is intrinsic multiplication by three

The equality is first proved as an equality of ring maps on the actual
faithful localization at the tangent and division denominators. The
separated-target equalizer then extends it to the original projective
scheme. No comparison using only field-valued points occurs.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits Tripling
universe u
variable {A : Type u} [CommRing A] (a1 a3 : A)
local notation "W₃" => Tripling.curve a1 a3
local notation "j₃" => triplingComparisonMap a1 a3
local notation "L₃" => TriplingComparisonRing a1 a3

def triplingComparisonFromPsi : TriplingAffineDomain a1 a3 →+* L₃ :=
  Localization.awayLift j₃ (affineTriplingPsi a1 a3) (triplingComparisonPsi_isUnit a1 a3)

@[simp] theorem triplingComparisonFromPsi_map (b : AffineCoordinateRing W₃) :
    triplingComparisonFromPsi a1 a3 (algebraMap (AffineCoordinateRing W₃)
      (TriplingAffineDomain a1 a3) b) = j₃ b := by
  unfold triplingComparisonFromPsi
  exact IsLocalization.Away.lift_eq _ _ _

theorem triplingComparisonFromPsi_inversePsi :
    triplingComparisonFromPsi a1 a3 (inversePsi a1 a3) = triplingPsiInverse a1 a3 := by
  apply (triplingComparisonPsi_isUnit a1 a3).mul_left_cancel
  have h := congrArg (triplingComparisonFromPsi a1 a3) (psi_mul_inversePsi a1 a3)
  simpa only [RingHom.map_mul (α := TriplingAffineDomain a1 a3) (β := L₃)
      (triplingComparisonFromPsi a1 a3),
    RingHom.map_one (triplingComparisonFromPsi a1 a3), triplingComparisonFromPsi_map,
    triplingPsi_mul_inverse] using! h

@[reassoc] theorem triplingComparisonFromPsi_source :
    Spec.map (CommRingCat.ofHom (triplingComparisonFromPsi a1 a3)) ≫
      triplingAffineSourceι a1 a3 = triplingComparisonInclusion a1 a3 := by
  simp only [triplingAffineSourceι, triplingComparisonInclusion, affineChartInclusion,
    ← Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro b
  exact triplingComparisonFromPsi_map a1 a3 (chartToAffine W₃ b)

def explicitTriplingComparisonPullback : AffineCoordinateRing W₃ →+* L₃ :=
  (triplingComparisonFromPsi a1 a3).comp (triplingAffinePullback a1 a3)

@[reassoc] theorem triplingComparisonInclusion_explicit
    (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3))) :
    triplingComparisonInclusion a1 a3 ≫ Tripling.projectiveTripling a1 a3 hΔ =
      Spec.map (CommRingCat.ofHom (explicitTriplingComparisonPullback a1 a3)) ≫
        affineChartInclusion W₃ := by
  rw [← triplingComparisonFromPsi_source, Category.assoc,
    triplingAffineSourceι_projectiveTripling]
  change Spec.map (CommRingCat.ofHom (triplingComparisonFromPsi a1 a3)) ≫
    Spec.map (CommRingCat.ofHom (triplingAffinePullback a1 a3)) ≫ affineChartInclusion W₃ = _
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

theorem explicitTriplingComparisonPullback_base
    (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3))) (a : A) :
    explicitTriplingComparisonPullback a1 a3 (algebraMap A (AffineCoordinateRing W₃) a) =
      triplingComparisonBase a1 a3 a := by
  have he := congrArg (fun f => f ≫ structureMorphism W₃)
    (triplingComparisonInclusion_explicit a1 a3 hΔ)
  simp only [Category.assoc, Tripling.projectiveTripling_over,
    affineChartInclusion_over] at he
  change (Spec.map (CommRingCat.ofHom j₃) ≫ affineChartInclusion W₃) ≫
      structureMorphism W₃ = _ at he
  rw [Category.assoc, affineChartInclusion_over] at he
  simp only [← Spec.map_comp] at he
  have hr := congrArg CommRingCat.Hom.hom (Spec.map_injective he)
  exact (RingHom.congr_fun hr a).symm

private theorem map_npoly {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a1 a3 x : R) :
    f (TripleFormula.npoly a1 a3 x) = TripleFormula.npoly (f a1) (f a3) (f x) := by
  simp only [TripleFormula.npoly, TripleFormula.psi3,
    RingHom.map_add (α := R) (β := S) f, RingHom.map_sub (α := R) (β := S) f,
    RingHom.map_mul (α := R) (β := S) f, RingHom.map_pow (α := R) (β := S) f,
    map_ofNat f]

private theorem map_omegaPoly {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (a1 a3 x y : R) :
    f (TripleFormula.omegaPoly a1 a3 x y) =
      TripleFormula.omegaPoly (f a1) (f a3) (f x) (f y) := by
  simp only [TripleFormula.omegaPoly, TripleFormula.ev4, TripleFormula.ev3,
    TripleFormula.ev2, TripleFormula.ev1, PolyNormalForm.peval_map (S := R) (S' := S) f, map_intCast f]

theorem explicitTriplingComparisonPullback_X :
    explicitTriplingComparisonPullback a1 a3 (affineX W₃) =
      TripleFormula.npoly (triplingComparisonBase a1 a3 a1)
        (triplingComparisonBase a1 a3 a3) (j₃ (affineX W₃)) * triplingPsiInverse a1 a3 ^ 2 := by
  simp only [explicitTriplingComparisonPullback, RingHom.comp_apply,
    triplingAffinePullback_x,
    RingHom.map_mul (α := TriplingAffineDomain a1 a3) (β := L₃)
      (triplingComparisonFromPsi a1 a3),
    RingHom.map_pow (α := TriplingAffineDomain a1 a3) (β := L₃)
      (triplingComparisonFromPsi a1 a3), triplingComparisonFromPsi_map,
    triplingComparisonFromPsi_inversePsi, affineTriplingN, map_npoly,
    triplingComparisonBase]

theorem explicitTriplingComparisonPullback_Y :
    explicitTriplingComparisonPullback a1 a3 (affineY W₃) =
      TripleFormula.omegaPoly (triplingComparisonBase a1 a3 a1)
        (triplingComparisonBase a1 a3 a3) (j₃ (affineX W₃)) (j₃ (affineY W₃)) *
          triplingPsiInverse a1 a3 ^ 3 := by
  simp only [explicitTriplingComparisonPullback, RingHom.comp_apply,
    triplingAffinePullback_y,
    RingHom.map_mul (α := TriplingAffineDomain a1 a3) (β := L₃)
      (triplingComparisonFromPsi a1 a3),
    RingHom.map_pow (α := TriplingAffineDomain a1 a3) (β := L₃)
      (triplingComparisonFromPsi a1 a3), triplingComparisonFromPsi_map,
    triplingComparisonFromPsi_inversePsi, affineTriplingOmega, map_omegaPoly,
    triplingComparisonBase]

theorem intrinsicTriplingAffinePullback_eq_explicit
    (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3))) :
    intrinsicTriplingAffinePullback a1 a3 = explicitTriplingComparisonPullback a1 a3 := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      change intrinsicTriplingAffinePullback a1 a3 (algebraMap A (AffineCoordinateRing W₃) a) =
        explicitTriplingComparisonPullback a1 a3 (algebraMap A (AffineCoordinateRing W₃) a)
      rw [intrinsicTriplingAffinePullback_base, explicitTriplingComparisonPullback_base a1 a3 hΔ]
    · change intrinsicTriplingAffinePullback a1 a3 (affineX W₃) =
        explicitTriplingComparisonPullback a1 a3 (affineX W₃)
      rw [intrinsicTriplingAffinePullback_X, explicitTriplingComparisonPullback_X]
  · change intrinsicTriplingAffinePullback a1 a3 (affineY W₃) =
      explicitTriplingComparisonPullback a1 a3 (affineY W₃)
    rw [intrinsicTriplingAffinePullback_Y, explicitTriplingComparisonPullback_Y]

variable [hE : (Tripling.curve a1 a3 : WeierstrassCurve A).IsElliptic]

/-- The constructed degree-nine map is multiplication by three on the
original projective group scheme, including over nonreduced bases. -/
theorem projectiveMultiplicationBy_three_eq_tripling
    (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3))) (h3 : IsUnit (3 : A)) :
    projectiveMultiplicationBy W₃ 3 = Tripling.projectiveTripling a1 a3 hΔ := by
  have ha3 : IsUnit a3 :=
    (isUnit_pow_iff (by decide : (3 : ℕ) ≠ 0)).mp
      (((Commute.all (a3 ^ 3) (a1 ^ 3 - 27 * a3)).isUnit_mul_iff).mp hΔ).1
  letI : IsSchemeTheoreticallyDominant (triplingComparisonInclusion a1 a3) :=
    triplingComparisonInclusion_isSchemeTheoreticallyDominant a1 a3 ha3 h3
  letI : IsSeparated (structureMorphism W₃) := by
    dsimp only [structureMorphism]
    infer_instance
  apply schemeMorphisms_eq_of_schemeTheoreticallyDominant (structureMorphism W₃)
    ((CommGroupSchemeOver.mulByN_comp_hom (projectiveCommGroupScheme W₃) 3).trans
      (Tripling.projectiveTripling_over a1 a3 hΔ).symm)
    (triplingComparisonInclusion a1 a3)
  change triplingComparisonInclusion a1 a3 ≫ projectiveMultiplicationBy W₃ 3 =
    triplingComparisonInclusion a1 a3 ≫ Tripling.projectiveTripling a1 a3 hΔ
  rw [triplingComparisonInclusion_multiplicationByThree a1 a3,
    triplingComparisonInclusion_explicit a1 a3 hΔ,
    intrinsicTriplingAffinePullback_eq_explicit a1 a3 hΔ]

/-- The actual intrinsic [3]-kernel is the existing explicit zero fibre.
This is a pullback isomorphism, not merely a bijection on field points. -/
def intrinsicThreeTorsionZeroFibreIso
    (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3))) (h3 : IsUnit (3 : A)) :
    (projectiveTorsionScheme W₃ 3).carrier ≅
      pullback (Tripling.projectiveTripling a1 a3 hΔ) (zeroSection W₃) :=
  pullback.congrHom (projectiveMultiplicationBy_three_eq_tripling a1 a3 hΔ h3)
    (yOriginSection_eq_zeroSection W₃)

@[reassoc] theorem intrinsicThreeTorsionZeroFibreIso_over
    (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3))) (h3 : IsUnit (3 : A)) :
    (intrinsicThreeTorsionZeroFibreIso a1 a3 hΔ h3).hom ≫
      pullback.snd (Tripling.projectiveTripling a1 a3 hΔ) (zeroSection W₃) =
        (projectiveTorsionScheme W₃ 3).hom := by
  change _ = pullback.snd (projectiveMultiplicationBy W₃ 3) (yOriginSection W₃)
  simp only [intrinsicThreeTorsionZeroFibreIso, pullback.congrHom_hom, pullback.map,
    pullback.lift_snd, Category.comp_id]

@[reassoc] theorem intrinsicThreeTorsionZeroFibreIso_inclusion
    (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3))) (h3 : IsUnit (3 : A)) :
    (intrinsicThreeTorsionZeroFibreIso a1 a3 hΔ h3).hom ≫
      pullback.fst (Tripling.projectiveTripling a1 a3 hΔ) (zeroSection W₃) =
        projectiveTorsionInclusion W₃ 3 := by
  change _ = pullback.fst (projectiveMultiplicationBy W₃ 3) (yOriginSection W₃)
  simp only [intrinsicThreeTorsionZeroFibreIso, pullback.congrHom_hom, pullback.map,
    pullback.lift_fst, Category.comp_id]

def intrinsicThreeTorsionZeroFibreOverIso
    (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3))) (h3 : IsUnit (3 : A)) :
    Over.mk (projectiveTorsionScheme W₃ 3).hom ≅
      Over.mk (pullback.snd (Tripling.projectiveTripling a1 a3 hΔ) (zeroSection W₃)) :=
  Over.isoMk (intrinsicThreeTorsionZeroFibreIso a1 a3 hΔ h3)
    (intrinsicThreeTorsionZeroFibreIso_over a1 a3 hΔ h3)

end VasiuICM.WeierstrassCubic
