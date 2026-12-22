import RequestProject.Vasiu.WeierstrassCubicAffineSectionAddition

/-! # Actual doubling of affine sections from tangent certificates

The diagonal lifts to the genuine tangent neighborhood whenever its Y partial
derivative is a unit. Cleared tangent identities then identify the resulting
projective sum over an arbitrary commutative coefficient ring.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

local instance : DistribMulAction (AffineCoordinateRing W) (AffineCoordinateRing W) :=
  (Semiring.toModule : Module (AffineCoordinateRing W) (AffineCoordinateRing W)).toDistribMulAction

local instance : DistribMulAction (SecantPairRing W) (SecantPairRing W) :=
  (Semiring.toModule : Module (SecantPairRing W) (SecantPairRing W)).toDistribMulAction

private theorem affineSectionTangentPair_denominator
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

private def affineSectionTangentMap (f : AffineCoordinateRing W →ₐ[A] A)
    (hd : IsUnit (2 * f (affineY W) + W.a₁ * f (affineX W) + W.a₃)) :
    TangentNeighborhoodRing W →+* A :=
  Localization.awayLift (f.toRingHom.comp (tangentPairDiagonal W))
    (tangentDenominator W)
    (by rw [affineSectionTangentPair_denominator]; exact hd)

private theorem affineSectionTangentMap_map (f : AffineCoordinateRing W →ₐ[A] A)
    (hd : IsUnit (2 * f (affineY W) + W.a₁ * f (affineX W) + W.a₃))
    (b : SecantPairRing W) :
    affineSectionTangentMap W f hd
        (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W) b) =
      f (tangentPairDiagonal W b) := by
  unfold affineSectionTangentMap
  exact IsLocalization.Away.lift_eq _ _ _

private theorem affineSectionTangentMap_left (f : AffineCoordinateRing W →ₐ[A] A)
    (hd : IsUnit (2 * f (affineY W) + W.a₁ * f (affineX W) + W.a₃))
    (b : AffineCoordinateRing W) :
    affineSectionTangentMap W f hd (tangentNeighborhoodLeft W b) = f b := by
  change affineSectionTangentMap W f hd
    (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W) (tangentPairLeft W b)) = _
  rw [affineSectionTangentMap_map, tangentPairDiagonal_left]

private theorem affineSectionTangentMap_right (f : AffineCoordinateRing W →ₐ[A] A)
    (hd : IsUnit (2 * f (affineY W) + W.a₁ * f (affineX W) + W.a₃))
    (b : AffineCoordinateRing W) :
    affineSectionTangentMap W f hd (tangentNeighborhoodRight W b) = f b := by
  change affineSectionTangentMap W f hd
    (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W) (tangentPairRight W b)) = _
  rw [affineSectionTangentMap_map, tangentPairDiagonal_right]

private theorem affineSectionTangentMap_base (f : AffineCoordinateRing W →ₐ[A] A)
    (hd : IsUnit (2 * f (affineY W) + W.a₁ * f (affineX W) + W.a₃)) (a : A) :
    affineSectionTangentMap W f hd (tangentNeighborhoodBaseMap W a) = a := by
  rw [← tangentNeighborhoodLeft_base, affineSectionTangentMap_left]
  exact f.commutes a

private theorem affineSectionTangentMap_slope (f : AffineCoordinateRing W →ₐ[A] A)
    (hd : IsUnit (2 * f (affineY W) + W.a₁ * f (affineX W) + W.a₃)) :
    affineSectionTangentMap W f hd (tangentNeighborhoodSlope W) *
        (2 * f (affineY W) + W.a₁ * f (affineX W) + W.a₃) =
      3 * f (affineX W) ^ 2 + 2 * W.a₂ * f (affineX W) + W.a₄ -
        W.a₁ * f (affineY W) := by
  let p := affineSectionTangentMap W f hd
  have hi := congrArg p (tangentNeighborhoodInverse_mul_denominator W)
  simp only [RingHom.map_mul (α := TangentNeighborhoodRing W) (β := A) p,
    RingHom.map_add (α := TangentNeighborhoodRing W) (β := A) p,
    RingHom.map_one (α := TangentNeighborhoodRing W) (β := A) p,
    p, affineSectionTangentMap_left, affineSectionTangentMap_right,
    affineSectionTangentMap_base] at hi
  rw [tangentNeighborhoodSlope_formula]
  simp only [RingHom.map_mul (α := TangentNeighborhoodRing W) (β := A)
      (affineSectionTangentMap W f hd),
    RingHom.map_add (α := TangentNeighborhoodRing W) (β := A)
      (affineSectionTangentMap W f hd),
    RingHom.map_sub (α := TangentNeighborhoodRing W) (β := A)
      (affineSectionTangentMap W f hd),
    RingHom.map_pow (α := TangentNeighborhoodRing W) (β := A)
      (affineSectionTangentMap W f hd),
    affineSectionTangentMap_left, affineSectionTangentMap_right,
    affineSectionTangentMap_base]
  linear_combination
    (3 * f (affineX W) ^ 2 + 2 * W.a₂ * f (affineX W) + W.a₄ -
      W.a₁ * f (affineY W)) * hi

private theorem affineSectionTangentMap_pair (f : AffineCoordinateRing W →ₐ[A] A)
    (hd : IsUnit (2 * f (affineY W) + W.a₁ * f (affineX W) + W.a₃)) :
    Spec.map (CommRingCat.ofHom (affineSectionTangentMap W f hd)) ≫
      tangentNeighborhoodOpenInclusion W = affineAlgSectionPair W f f := by
  apply pullback.hom_ext
  · rw [Category.assoc, tangentNeighborhoodOpenInclusion_fst,
      ← Category.assoc, ← Spec.map_comp]
    simp only [affineAlgSectionPair, pullback.lift_fst, affineAlgSection]
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext (affineSectionTangentMap_left W f hd))
  · rw [Category.assoc, tangentNeighborhoodOpenInclusion_snd,
      ← Category.assoc, ← Spec.map_comp]
    simp only [affineAlgSectionPair, pullback.lift_snd, affineAlgSection]
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext (affineSectionTangentMap_right W f hd))

/-- A unit tangent denominator and the two cleared tangent identities determine
the actual projective double of an affine section. -/
theorem affineAlgSection_double_tangent [W.IsElliptic]
    (f h : AffineCoordinateRing W →ₐ[A] A)
    (hd : IsUnit (2 * f (affineY W) + W.a₁ * f (affineX W) + W.a₃))
    (hX : (h (affineX W) + 2 * f (affineX W) + W.a₂) *
        (2 * f (affineY W) + W.a₁ * f (affineX W) + W.a₃) ^ 2 =
      (3 * f (affineX W) ^ 2 + 2 * W.a₂ * f (affineX W) + W.a₄ -
        W.a₁ * f (affineY W)) ^ 2 +
      W.a₁ * (3 * f (affineX W) ^ 2 + 2 * W.a₂ * f (affineX W) + W.a₄ -
        W.a₁ * f (affineY W)) *
          (2 * f (affineY W) + W.a₁ * f (affineX W) + W.a₃))
    (hY : (h (affineY W) + W.a₁ * h (affineX W) + W.a₃ + f (affineY W)) *
        (2 * f (affineY W) + W.a₁ * f (affineX W) + W.a₃) =
      -(3 * f (affineX W) ^ 2 + 2 * W.a₂ * f (affineX W) + W.a₄ -
        W.a₁ * f (affineY W)) * (h (affineX W) - f (affineX W))) :
    affineAlgSectionPair W f f ≫ projectiveAddition W = affineAlgSection W h := by
  let p := affineSectionTangentMap W f hd
  let s := p (tangentNeighborhoodSlope W)
  let x := f (affineX W)
  let y := f (affineY W)
  let x₃ := h (affineX W)
  let y₃ := h (affineY W)
  let d := 2 * y + W.a₁ * x + W.a₃
  let n := 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y
  have hs : s * d = n := affineSectionTangentMap_slope W f hd
  change IsUnit d at hd
  change (x₃ + 2 * x + W.a₂) * d ^ 2 = n ^ 2 + W.a₁ * n * d at hX
  change (y₃ + W.a₁ * x₃ + W.a₃ + y) * d = -n * (x₃ - x) at hY
  have hx : p (tangentNeighborhoodSumRingHom W (affineX W)) = h (affineX W) := by
    rw [tangentNeighborhoodSumRingHom_X]
    change p (tangentNeighborhoodSlope W ^ 2 +
      tangentNeighborhoodBaseMap W W.a₁ * tangentNeighborhoodSlope W -
      tangentNeighborhoodBaseMap W W.a₂ - tangentNeighborhoodLeft W (affineX W) -
      tangentNeighborhoodRight W (affineX W)) = _
    simp only [RingHom.map_sub (α := TangentNeighborhoodRing W) (β := A) p,
      RingHom.map_add (α := TangentNeighborhoodRing W) (β := A) p,
      RingHom.map_pow (α := TangentNeighborhoodRing W) (β := A) p,
      RingHom.map_mul (α := TangentNeighborhoodRing W) (β := A) p,
      p, affineSectionTangentMap_left, affineSectionTangentMap_right,
      affineSectionTangentMap_base]
    change s ^ 2 + W.a₁ * s - W.a₂ - x - x = x₃
    apply (hd.pow 2).mul_right_cancel
    linear_combination (s * d + n + W.a₁ * d) * hs - hX
  have hy : p (tangentNeighborhoodSumRingHom W (affineY W)) = h (affineY W) := by
    have hx' : p (tangentNeighborhoodSumX W) = h (affineX W) := by
      simpa only [tangentNeighborhoodSumRingHom_X] using! hx
    rw [tangentNeighborhoodSumRingHom_Y]
    change p (-(tangentNeighborhoodSlope W *
      (tangentNeighborhoodSumX W - tangentNeighborhoodLeft W (affineX W)) +
      tangentNeighborhoodLeft W (affineY W)) -
      tangentNeighborhoodBaseMap W W.a₁ * tangentNeighborhoodSumX W -
      tangentNeighborhoodBaseMap W W.a₃) = _
    simp only [RingHom.map_sub (α := TangentNeighborhoodRing W) (β := A) p,
      RingHom.map_neg (α := TangentNeighborhoodRing W) (β := A) p,
      RingHom.map_add (α := TangentNeighborhoodRing W) (β := A) p,
      RingHom.map_mul (α := TangentNeighborhoodRing W) (β := A) p,
      hx', p, affineSectionTangentMap_left, affineSectionTangentMap_base]
    change -(s * (x₃ - x) + y) - W.a₁ * x₃ - W.a₃ = y₃
    apply hd.mul_right_cancel
    linear_combination -(x₃ - x) * hs - hY
  have he : p.comp (tangentNeighborhoodSumRingHom W) = h.toRingHom := by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro a
        change p (tangentNeighborhoodSumRingHom W
          (algebraMap A (AffineCoordinateRing W) a)) = h (algebraMap A (AffineCoordinateRing W) a)
        rw [tangentNeighborhoodSumRingHom_base]
        exact (affineSectionTangentMap_base W f hd a).trans (h.commutes a).symm
      · exact hx
    · exact hy
  rw [← affineSectionTangentMap_pair W f hd, Category.assoc, projectiveAddition_tangent]
  simp only [tangentNeighborhoodSum, affineAlgSection, ← Category.assoc, ← Spec.map_comp]
  congr 2
  exact CommRingCat.hom_ext he

end VasiuICM.WeierstrassCubic
