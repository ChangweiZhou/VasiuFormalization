import RequestProject.Vasiu.WeierstrassCubicIntrinsicTriplingGeometry

/-! # Actual addition of affine sections from chord certificates

Division-free coordinate certificates are compared with the genuine secant
restriction of the constructed projective addition, over the coefficient ring.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

local instance : DistribMulAction (AffineCoordinateRing W) (AffineCoordinateRing W) :=
  (Semiring.toModule : Module (AffineCoordinateRing W) (AffineCoordinateRing W)).toDistribMulAction

def affineAlgSection (f : AffineCoordinateRing W →ₐ[A] A) :
    Spec (CommRingCat.of A) ⟶ projectiveScheme W :=
  Spec.map (CommRingCat.ofHom f.toRingHom) ≫ affineChartInclusion W

@[reassoc] theorem affineAlgSection_over (f : AffineCoordinateRing W →ₐ[A] A) :
    affineAlgSection W f ≫ structureMorphism W = 𝟙 _ := by
  rw [affineAlgSection, Category.assoc, affineChartInclusion_over, ← Spec.map_comp]
  have hf : CommRingCat.ofHom (algebraMap A (AffineCoordinateRing W)) ≫
      CommRingCat.ofHom f.toRingHom = 𝟙 (CommRingCat.of A) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact f.commutes a
  rw [hf, Spec.map_id]

def affineAlgSectionPair (f g : AffineCoordinateRing W →ₐ[A] A) :
    Spec (CommRingCat.of A) ⟶ pullback (structureMorphism W) (structureMorphism W) :=
  pullback.lift (affineAlgSection W f) (affineAlgSection W g)
    (by rw [affineAlgSection_over, affineAlgSection_over])

private def affineSectionPairMap (f g : AffineCoordinateRing W →ₐ[A] A) :
    SecantPairRing W →+* A :=
  (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)).toRingHom

private theorem affineSectionPairMap_left (f g : AffineCoordinateRing W →ₐ[A] A)
    (b : AffineCoordinateRing W) :
    affineSectionPairMap W f g (tangentPairLeft W b) = f b := by
  change Algebra.TensorProduct.lift _ _ _ (b ⊗ₜ[A] (1 : AffineCoordinateRing W)) = _
  simp only [Algebra.TensorProduct.lift_tmul, map_one, mul_one]

private theorem affineSectionPairMap_right (f g : AffineCoordinateRing W →ₐ[A] A)
    (b : AffineCoordinateRing W) :
    affineSectionPairMap W f g (tangentPairRight W b) = g b := by
  change Algebra.TensorProduct.lift _ _ _ ((1 : AffineCoordinateRing W) ⊗ₜ[A] b) = _
  simp only [Algebra.TensorProduct.lift_tmul, map_one, one_mul]

private theorem affineSectionPairMap_difference (f g : AffineCoordinateRing W →ₐ[A] A) :
    affineSectionPairMap W f g (secantDifference W) = f (affineX W) - g (affineX W) := by
  change affineSectionPairMap W f g
    (tangentPairLeft W (affineX W) - tangentPairRight W (affineX W)) = _
  rw [RingHom.map_sub, affineSectionPairMap_left, affineSectionPairMap_right]

private def affineSectionSecantMap (f g : AffineCoordinateRing W →ₐ[A] A)
    (hd : IsUnit (f (affineX W) - g (affineX W))) : SecantRing W →+* A :=
  Localization.awayLift (affineSectionPairMap W f g) (secantDifference W)
    (by rw [affineSectionPairMap_difference]; exact hd)

private theorem affineSectionSecantMap_map (f g : AffineCoordinateRing W →ₐ[A] A)
    (hd : IsUnit (f (affineX W) - g (affineX W))) (b : SecantPairRing W) :
    affineSectionSecantMap W f g hd (algebraMap (SecantPairRing W) (SecantRing W) b) =
      affineSectionPairMap W f g b := by
  unfold affineSectionSecantMap
  exact IsLocalization.Away.lift_eq _ _ _

private theorem affineSectionSecantMap_left (f g : AffineCoordinateRing W →ₐ[A] A)
    (hd : IsUnit (f (affineX W) - g (affineX W))) (b : AffineCoordinateRing W) :
    affineSectionSecantMap W f g hd (secantLeft W b) = f b := by
  change affineSectionSecantMap W f g hd
    (algebraMap (SecantPairRing W) (SecantRing W) (tangentPairLeft W b)) = _
  rw [affineSectionSecantMap_map, affineSectionPairMap_left]

private theorem affineSectionSecantMap_right (f g : AffineCoordinateRing W →ₐ[A] A)
    (hd : IsUnit (f (affineX W) - g (affineX W))) (b : AffineCoordinateRing W) :
    affineSectionSecantMap W f g hd (secantRight W b) = g b := by
  change affineSectionSecantMap W f g hd
    (algebraMap (SecantPairRing W) (SecantRing W) (tangentPairRight W b)) = _
  rw [affineSectionSecantMap_map, affineSectionPairMap_right]

private theorem affineSectionSecantMap_base (f g : AffineCoordinateRing W →ₐ[A] A)
    (hd : IsUnit (f (affineX W) - g (affineX W))) (a : A) :
    affineSectionSecantMap W f g hd (secantBaseMap W a) = a := by
  rw [← secantLeft_base, affineSectionSecantMap_left]
  exact f.commutes a

private theorem affineSectionSecantMap_pair (f g : AffineCoordinateRing W →ₐ[A] A)
    (hd : IsUnit (f (affineX W) - g (affineX W))) :
    Spec.map (CommRingCat.ofHom (affineSectionSecantMap W f g hd)) ≫
      secantOpenInclusion W = affineAlgSectionPair W f g := by
  apply pullback.hom_ext
  · rw [Category.assoc, secantOpenInclusion_fst, ← Category.assoc, ← Spec.map_comp]
    simp only [affineAlgSectionPair, pullback.lift_fst, affineAlgSection]
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext (affineSectionSecantMap_left W f g hd))
  · rw [Category.assoc, secantOpenInclusion_snd, ← Category.assoc, ← Spec.map_comp]
    simp only [affineAlgSectionPair, pullback.lift_snd, affineAlgSection]
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext (affineSectionSecantMap_right W f g hd))

/-- A unit secant denominator and the two cleared chord identities determine
the actual projective sum of the affine sections. -/
theorem affineAlgSection_add_secant [W.IsElliptic]
    (f g h : AffineCoordinateRing W →ₐ[A] A)
    (hd : IsUnit (f (affineX W) - g (affineX W)))
    (hX : (h (affineX W) + f (affineX W) + g (affineX W) + W.a₂) *
        (f (affineX W) - g (affineX W)) ^ 2 =
      (f (affineY W) - g (affineY W)) ^ 2 +
        W.a₁ * (f (affineY W) - g (affineY W)) * (f (affineX W) - g (affineX W)))
    (hY : (h (affineY W) + W.a₁ * h (affineX W) + W.a₃ + f (affineY W)) *
        (f (affineX W) - g (affineX W)) =
      -((f (affineY W) - g (affineY W)) * (h (affineX W) - f (affineX W)))) :
    affineAlgSectionPair W f g ≫ projectiveAddition W = affineAlgSection W h := by
  let p := affineSectionSecantMap W f g hd
  let s := p (secantSlope W)
  have hs : s * (f (affineX W) - g (affineX W)) = f (affineY W) - g (affineY W) := by
    simpa only [p, s, affineSectionSecantMap_left, affineSectionSecantMap_right]
      using secantMap_slope W p
  have hx : p (secantSumRingHom W (affineX W)) = h (affineX W) := by
    rw [secantMap_sumX]
    simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.map, RingHom.comp_apply,
      p, affineSectionSecantMap_left, affineSectionSecantMap_right, affineSectionSecantMap_base]
    change s ^ 2 + W.a₁ * s - W.a₂ - f (affineX W) - g (affineX W) = h (affineX W)
    apply (hd.pow 2).mul_right_cancel
    linear_combination
      (s * (f (affineX W) - g (affineX W)) + (f (affineY W) - g (affineY W)) +
        W.a₁ * (f (affineX W) - g (affineX W))) * hs - hX
  have hy : p (secantSumRingHom W (affineY W)) = h (affineY W) := by
    have hf := secantMap_sumY W p
    have hfx := secantMap_sumX W p
    simp only [WeierstrassCurve.map, RingHom.comp_apply, p,
      affineSectionSecantMap_left, affineSectionSecantMap_right, affineSectionSecantMap_base] at hf hfx
    change p (secantSumRingHom W (affineX W)) = W.toAffine.addX
      (f (affineX W)) (g (affineX W)) s at hfx
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, ← hfx, hx] at hf
    rw [hf]
    apply hd.mul_right_cancel
    linear_combination -(h (affineX W) - f (affineX W)) * hs - hY
  have he : p.comp (secantSumRingHom W) = h.toRingHom := by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro a
        change p (secantSumRingHom W (algebraMap A (AffineCoordinateRing W) a)) = h (algebraMap A (AffineCoordinateRing W) a)
        rw [secantSumRingHom_base]
        exact (affineSectionSecantMap_base W f g hd a).trans (h.commutes a).symm
      · exact hx
    · exact hy
  rw [← affineSectionSecantMap_pair W f g hd, Category.assoc, projectiveAddition_secant]
  simp only [secantSum, affineAlgSection, ← Category.assoc, ← Spec.map_comp]
  congr 2
  exact CommRingCat.hom_ext he

/-- Opposite affine coordinates give the genuine group inverse. -/
theorem affineAlgSection_add_opposite [W.IsElliptic]
    (f g : AffineCoordinateRing W →ₐ[A] A)
    (hx : g (affineX W) = f (affineX W))
    (hy : g (affineY W) = -f (affineY W) - W.a₁ * f (affineX W) - W.a₃) :
    affineAlgSectionPair W f g ≫ projectiveAddition W = yOriginSection W := by
  have he : f.toRingHom.comp (affineNegationRingHom W) = g.toRingHom := by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro a
        change f (affineNegationRingHom W (algebraMap A (AffineCoordinateRing W) a)) =
          g (algebraMap A (AffineCoordinateRing W) a)
        rw [affineNegationRingHom_base, f.commutes, g.commutes]
      · change f (affineNegationRingHom W (affineX W)) = g (affineX W)
        rw [affineNegationRingHom_X, hx]
    · change f (affineNegationRingHom W (affineY W)) = g (affineY W)
      rw [affineNegationRingHom_Y, map_sub, map_sub, map_neg, map_mul,
        f.commutes, f.commutes, hy]
      rfl
  have hn : affineAlgSection W f ≫ projectiveNegation W = affineAlgSection W g := by
    rw [affineAlgSection, Category.assoc, projectiveNegation_affine]
    simp only [affineNegation, affineAlgSection, ← Category.assoc, ← Spec.map_comp]
    congr 2
    exact CommRingCat.hom_ext he
  have hp : affineAlgSectionPair W f g = affineAlgSection W f ≫ projectiveInversePair W := by
    apply pullback.hom_ext
    · simp only [affineAlgSectionPair, pullback.lift_fst, Category.assoc,
        projectiveInversePair_fst, Category.comp_id]
    · simp only [affineAlgSectionPair, pullback.lift_snd, Category.assoc,
        projectiveInversePair_snd, hn]
  rw [hp, Category.assoc, projectiveInversePair_addition,
    ← Category.assoc, affineAlgSection_over, Category.id_comp]

end VasiuICM.WeierstrassCubic
