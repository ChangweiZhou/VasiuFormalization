import RequestProject.Vasiu.WeierstrassCubicAffineSectionTangent

/-! # Recovering tangent coordinates from the actual projective double

Over an arbitrary commutative ring, the unit tangent denominator constructs
an actual lift to the tangent neighborhood. An equality in the original
projective group law therefore forces its cleared X-coordinate identity.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic.AffineTangentConverse
open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

local instance : DistribMulAction (AffineCoordinateRing W) (AffineCoordinateRing W) :=
  (Semiring.toModule : Module (AffineCoordinateRing W) (AffineCoordinateRing W)).toDistribMulAction

local instance : DistribMulAction (SecantPairRing W) (SecantPairRing W) :=
  (Semiring.toModule : Module (SecantPairRing W) (SecantPairRing W)).toDistribMulAction

theorem sectionTangentPair_denominator
    (f : AffineCoordinateRing W →ₐ[A] A) :
    (f.toRingHom.comp (tangentPairDiagonal W)) (tangentDenominator W) =
      2 * f (affineY W) + W.a₁ * f (affineX W) + W.a₃ := by
  simp only [RingHom.comp_apply, tangentDenominator,
    RingHom.map_add (α := SecantPairRing W) (β := AffineCoordinateRing W)
      (tangentPairDiagonal W),
    RingHom.map_mul (α := SecantPairRing W) (β := AffineCoordinateRing W)
      (tangentPairDiagonal W),
    tangentPairDiagonal_left, tangentPairDiagonal_right, tangentPairDiagonal_base,
    RingHom.map_add (α := AffineCoordinateRing W) (β := A) f.toRingHom,
    RingHom.map_mul (α := AffineCoordinateRing W) (β := A) f.toRingHom]
  change f (affineY W) + f (affineY W) +
    f (algebraMap A (AffineCoordinateRing W) W.a₁) * f (affineX W) +
    f (algebraMap A (AffineCoordinateRing W) W.a₃) = _
  rw [f.commutes, f.commutes]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

def sectionTangentMap (f : AffineCoordinateRing W →ₐ[A] A)
    (hd : IsUnit (2 * f (affineY W) + W.a₁ * f (affineX W) + W.a₃)) :
    TangentNeighborhoodRing W →+* A :=
  Localization.awayLift (f.toRingHom.comp (tangentPairDiagonal W))
    (tangentDenominator W)
    (by rw [sectionTangentPair_denominator]; exact hd)

theorem sectionTangentMap_map (f : AffineCoordinateRing W →ₐ[A] A)
    (hd : IsUnit (2 * f (affineY W) + W.a₁ * f (affineX W) + W.a₃))
    (b : SecantPairRing W) :
    sectionTangentMap W f hd
        (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W) b) =
      f (tangentPairDiagonal W b) := by
  unfold sectionTangentMap
  exact IsLocalization.Away.lift_eq _ _ _

theorem sectionTangentMap_left (f : AffineCoordinateRing W →ₐ[A] A)
    (hd : IsUnit (2 * f (affineY W) + W.a₁ * f (affineX W) + W.a₃))
    (b : AffineCoordinateRing W) :
    sectionTangentMap W f hd (tangentNeighborhoodLeft W b) = f b := by
  change sectionTangentMap W f hd
    (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W) (tangentPairLeft W b)) = _
  rw [sectionTangentMap_map, tangentPairDiagonal_left]

theorem sectionTangentMap_right (f : AffineCoordinateRing W →ₐ[A] A)
    (hd : IsUnit (2 * f (affineY W) + W.a₁ * f (affineX W) + W.a₃))
    (b : AffineCoordinateRing W) :
    sectionTangentMap W f hd (tangentNeighborhoodRight W b) = f b := by
  change sectionTangentMap W f hd
    (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W) (tangentPairRight W b)) = _
  rw [sectionTangentMap_map, tangentPairDiagonal_right]

theorem sectionTangentMap_base (f : AffineCoordinateRing W →ₐ[A] A)
    (hd : IsUnit (2 * f (affineY W) + W.a₁ * f (affineX W) + W.a₃)) (a : A) :
    sectionTangentMap W f hd (tangentNeighborhoodBaseMap W a) = a := by
  rw [← tangentNeighborhoodLeft_base, sectionTangentMap_left]
  exact f.commutes a

theorem sectionTangentMap_slope (f : AffineCoordinateRing W →ₐ[A] A)
    (hd : IsUnit (2 * f (affineY W) + W.a₁ * f (affineX W) + W.a₃)) :
    sectionTangentMap W f hd (tangentNeighborhoodSlope W) *
        (2 * f (affineY W) + W.a₁ * f (affineX W) + W.a₃) =
      3 * f (affineX W) ^ 2 + 2 * W.a₂ * f (affineX W) + W.a₄ -
        W.a₁ * f (affineY W) := by
  let p := sectionTangentMap W f hd
  have hi := congrArg p (tangentNeighborhoodInverse_mul_denominator W)
  simp only [RingHom.map_mul (α := TangentNeighborhoodRing W) (β := A) p,
    RingHom.map_add (α := TangentNeighborhoodRing W) (β := A) p,
    RingHom.map_one (α := TangentNeighborhoodRing W) (β := A) p,
    p, sectionTangentMap_left, sectionTangentMap_right,
    sectionTangentMap_base] at hi
  rw [tangentNeighborhoodSlope_formula]
  simp only [RingHom.map_mul (α := TangentNeighborhoodRing W) (β := A)
      (sectionTangentMap W f hd),
    RingHom.map_add (α := TangentNeighborhoodRing W) (β := A)
      (sectionTangentMap W f hd),
    RingHom.map_sub (α := TangentNeighborhoodRing W) (β := A)
      (sectionTangentMap W f hd),
    RingHom.map_pow (α := TangentNeighborhoodRing W) (β := A)
      (sectionTangentMap W f hd),
    sectionTangentMap_left, sectionTangentMap_right,
    sectionTangentMap_base]
  linear_combination
    (3 * f (affineX W) ^ 2 + 2 * W.a₂ * f (affineX W) + W.a₄ -
      W.a₁ * f (affineY W)) * hi

theorem sectionTangentMap_pair (f : AffineCoordinateRing W →ₐ[A] A)
    (hd : IsUnit (2 * f (affineY W) + W.a₁ * f (affineX W) + W.a₃)) :
    Spec.map (CommRingCat.ofHom (sectionTangentMap W f hd)) ≫
      tangentNeighborhoodOpenInclusion W = affineAlgSectionPair W f f := by
  apply pullback.hom_ext
  · rw [Category.assoc, tangentNeighborhoodOpenInclusion_fst,
      ← Category.assoc, ← Spec.map_comp]
    simp only [affineAlgSectionPair, pullback.lift_fst, affineAlgSection]
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext (sectionTangentMap_left W f hd))
  · rw [Category.assoc, tangentNeighborhoodOpenInclusion_snd,
      ← Category.assoc, ← Spec.map_comp]
    simp only [affineAlgSectionPair, pullback.lift_snd, affineAlgSection]
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext (sectionTangentMap_right W f hd))

/-- Equality of the actual double with the original projective inverse forces
its tangent X-coordinate equation. No coordinate equality is supplied. -/
theorem cleared_tangent_X_of_double_eq_inverse [W.IsElliptic]
    (f : AffineCoordinateRing W →ₐ[A] A)
    (hd : IsUnit (2 * f (affineY W) + W.a₁ * f (affineX W) + W.a₃))
    (he : affineAlgSectionPair W f f ≫ projectiveAddition W =
      affineAlgSection W f ≫ projectiveNegation W) :
    (3 * f (affineX W) + W.a₂) *
        (2 * f (affineY W) + W.a₁ * f (affineX W) + W.a₃) ^ 2 =
      (3 * f (affineX W) ^ 2 + 2 * W.a₂ * f (affineX W) + W.a₄ -
        W.a₁ * f (affineY W)) ^ 2 +
      W.a₁ * (3 * f (affineX W) ^ 2 + 2 * W.a₂ * f (affineX W) + W.a₄ -
        W.a₁ * f (affineY W)) *
          (2 * f (affineY W) + W.a₁ * f (affineX W) + W.a₃) := by
  let p := sectionTangentMap W f hd
  let s := p (tangentNeighborhoodSlope W)
  let x := f (affineX W)
  let y := f (affineY W)
  let d := 2 * y + W.a₁ * x + W.a₃
  let n := 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y
  have hs : s * d = n := sectionTangentMap_slope W f hd
  rw [← sectionTangentMap_pair W f hd, Category.assoc,
    projectiveAddition_tangent] at he
  rw [affineAlgSection, Category.assoc, projectiveNegation_affine] at he
  simp only [tangentNeighborhoodSum, affineNegation,
    ← Category.assoc, ← Spec.map_comp] at he
  have hr := congrArg CommRingCat.Hom.hom
    (Spec.map_injective ((cancel_mono (affineChartInclusion W)).mp he))
  have hx : p (tangentNeighborhoodSumRingHom W (affineX W)) = f (affineX W) := by
    have h := RingHom.congr_fun hr (affineX W)
    change p (tangentNeighborhoodSumRingHom W (affineX W)) =
      f (affineNegationRingHom W (affineX W)) at h
    simpa only [affineNegationRingHom_X] using! h
  rw [tangentNeighborhoodSumRingHom_X] at hx
  change p (tangentNeighborhoodSlope W ^ 2 +
    tangentNeighborhoodBaseMap W W.a₁ * tangentNeighborhoodSlope W -
    tangentNeighborhoodBaseMap W W.a₂ - tangentNeighborhoodLeft W (affineX W) -
    tangentNeighborhoodRight W (affineX W)) = _ at hx
  simp only [RingHom.map_sub (α := TangentNeighborhoodRing W) (β := A) p,
    RingHom.map_add (α := TangentNeighborhoodRing W) (β := A) p,
    RingHom.map_pow (α := TangentNeighborhoodRing W) (β := A) p,
    RingHom.map_mul (α := TangentNeighborhoodRing W) (β := A) p,
    p, sectionTangentMap_left, sectionTangentMap_right,
    sectionTangentMap_base] at hx
  change s ^ 2 + W.a₁ * s - W.a₂ - x - x = x at hx
  change (3 * x + W.a₂) * d ^ 2 = n ^ 2 + W.a₁ * n * d
  linear_combination (s * d + n + W.a₁ * d) * hs - d ^ 2 * hx

end VasiuICM.WeierstrassCubic.AffineTangentConverse

#check VasiuICM.WeierstrassCubic.AffineTangentConverse.cleared_tangent_X_of_double_eq_inverse
