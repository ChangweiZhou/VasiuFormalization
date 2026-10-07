import RequestProject.Vasiu.WeierstrassCubicTangentNeighborhood

/-! # Denominator-cleared Weierstrass addition equations

In the accepted affine-pair ring, a denominator `d` and slope numerator `q`
give the triple `(d*r, v, d^3)`, where
`r = q^2 + a₁*q*d - (a₂+x₁+x₂)*d^2` and
`v = -(q+a₁*d)*r + (q*x₁-d*y₁-a₃*d)*d^2`.

For the actual secant numerator and denominator, and for the accepted tangent
numerator and denominator, these triples satisfy the actual homogeneous
Weierstrass equation over every commutative coefficient ring. The proof uses
the intrinsic affine equation and divided-difference identity without division
or cancellation.

These triples may vanish. This file does not assert that they define projective
points or scheme morphisms, or prove coverage, gluing, or group laws.
-/

noncomputable section

namespace VasiuICM.WeierstrassCubic

open scoped Polynomial.Bivariate

private def clearedAdditionTriple {R : Type*} [CommRing R]
    (V : WeierstrassCurve R) (x₁ x₂ y₁ d q : R) : Fin 3 → R :=
  let r := q ^ 2 + V.a₁ * q * d - (V.a₂ + x₁ + x₂) * d ^ 2
  ![d * r, -(q + V.a₁ * d) * r + (q * x₁ - d * y₁ - V.a₃ * d) * d ^ 2, d ^ 3]

private theorem clearedAdditionTriple_equation {R : Type*} [CommRing R]
    (V : WeierstrassCurve R) (x₁ x₂ y₁ y₂ d q : R)
    (h₁ : V.toAffine.Equation x₁ y₁)
    (hline : (x₂ - x₁) * q = (y₂ - y₁) * d)
    (hN : q * (y₁ + y₂ + V.a₁ * x₂ + V.a₃) =
      d * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 +
        V.a₂ * (x₁ + x₂) + V.a₄ - V.a₁ * y₁)) :
    V.toProjective.Equation (clearedAdditionTriple V x₁ x₂ y₁ d q) := by
  have h₁' := (WeierstrassCurve.Affine.equation_iff' x₁ y₁).mp h₁
  have hH : (x₂ - x₁) * q ^ 2 + (2 * y₁ + V.a₁ * x₂ + V.a₃) * q * d -
      (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 +
        V.a₂ * (x₁ + x₂) + V.a₄ - V.a₁ * y₁) * d ^ 2 = 0 := by
    linear_combination q * hline + d * hN
  simp only [WeierstrassCurve.Projective.equation_iff, clearedAdditionTriple,
    WeierstrassCurve.Projective.fin3_def_ext]
  linear_combination d ^ 9 * h₁' +
    d ^ 5 * (q ^ 2 + V.a₁ * q * d - (V.a₂ + x₁ + x₂) * d ^ 2 - d ^ 2 * x₁) * hH

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

private theorem cleared_affine_equation_of_ringHom {R : Type*} [CommRing R]
    (f : AffineCoordinateRing W →+* R) :
    (W.map (f.comp (algebraMap A (AffineCoordinateRing W)))).toAffine.Equation
      (f (affineX W)) (f (affineY W)) := by
  have he : Polynomial.eval₂RingHom
      (Polynomial.eval₂RingHom (f.comp (algebraMap A (AffineCoordinateRing W)))
        (f (affineX W))) (f (affineY W)) =
      f.comp (affineQuotientMap W) := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C] <;> rfl
      · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_C, Polynomial.eval₂_X, affineX]
    · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X, affineY]
  change (W.map _).toAffine.polynomial.evalEval _ _ = 0
  rw [WeierstrassCurve.Affine.map_polynomial, ← Polynomial.eval₂_eval₂RingHom_apply]
  change (Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (f.comp (algebraMap A (AffineCoordinateRing W)))
      (f (affineX W))) (f (affineY W))) W.toAffine.polynomial = 0
  rw [he]
  have hq : affineQuotientMap W W.toAffine.polynomial = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  change f (affineQuotientMap W W.toAffine.polynomial) = 0
  rw [hq, map_zero]

private theorem clearedPairLeft_equation :
    (W.map (algebraMap A (SecantPairRing W))).toAffine.Equation
      (tangentPairLeft W (affineX W)) (tangentPairLeft W (affineY W)) := by
  have hl : (tangentPairLeft W).comp (algebraMap A (AffineCoordinateRing W)) =
      algebraMap A (SecantPairRing W) := RingHom.ext (tangentPairLeft_base W)
  have h₁ := cleared_affine_equation_of_ringHom W (tangentPairLeft W)
  rw [hl] at h₁
  exact h₁

/-- The denominator-cleared addition triple in the actual affine-pair ring.
No nonvanishing condition is imposed on its entries. -/
def clearedAdditionCoordinates (d q : SecantPairRing W) : Fin 3 → SecantPairRing W :=
  clearedAdditionTriple (W.map (algebraMap A (SecantPairRing W)))
    (tangentPairLeft W (affineX W)) (tangentPairRight W (affineX W))
    (tangentPairLeft W (affineY W)) d q

/-- The actual secant triple, with denominator `x₁-x₂` and numerator `y₁-y₂`. -/
def clearedSecantCoordinates : Fin 3 → SecantPairRing W :=
  clearedAdditionCoordinates W (secantDifference W)
    (tangentPairLeft W (affineY W) - tangentPairRight W (affineY W))

/-- The actual tangent-neighborhood triple, with denominator `D` and numerator `N`. -/
def clearedTangentCoordinates : Fin 3 → SecantPairRing W :=
  clearedAdditionCoordinates W (tangentDenominator W) (tangentNumerator W)

/-- The actual secant triple satisfies the homogeneous equation, even where it vanishes. -/
theorem clearedSecantCoordinates_equation :
    (W.map (algebraMap A (SecantPairRing W))).toProjective.Equation
      (clearedSecantCoordinates W) := by
  have hline :
      (tangentPairRight W (affineX W) - tangentPairLeft W (affineX W)) *
          (tangentPairLeft W (affineY W) - tangentPairRight W (affineY W)) =
        (tangentPairRight W (affineY W) - tangentPairLeft W (affineY W)) *
          secantDifference W := by
    change
      (tangentPairRight W (affineX W) - tangentPairLeft W (affineX W)) *
          (tangentPairLeft W (affineY W) - tangentPairRight W (affineY W)) =
        (tangentPairRight W (affineY W) - tangentPairLeft W (affineY W)) *
          (tangentPairLeft W (affineX W) - tangentPairRight W (affineX W))
    ring
  have hN :
      (tangentPairLeft W (affineY W) - tangentPairRight W (affineY W)) *
          tangentDenominator W = secantDifference W * tangentNumerator W := by
    change
      (tangentPairLeft W (affineY W) - tangentPairRight W (affineY W)) *
          tangentDenominator W =
        (tangentPairLeft W (affineX W) - tangentPairRight W (affineX W)) *
          tangentNumerator W
    have hd := tangentPair_divided_difference W
    linear_combination -hd
  exact clearedAdditionTriple_equation (W.map (algebraMap A (SecantPairRing W)))
    (tangentPairLeft W (affineX W)) (tangentPairRight W (affineX W))
    (tangentPairLeft W (affineY W)) (tangentPairRight W (affineY W))
    (secantDifference W)
    (tangentPairLeft W (affineY W) - tangentPairRight W (affineY W))
    (clearedPairLeft_equation W) hline hN

/-- The actual tangent-neighborhood triple satisfies the homogeneous equation,
including on the diagonal and where the triple vanishes. -/
theorem clearedTangentCoordinates_equation :
    (W.map (algebraMap A (SecantPairRing W))).toProjective.Equation
      (clearedTangentCoordinates W) := by
  exact clearedAdditionTriple_equation (W.map (algebraMap A (SecantPairRing W)))
    (tangentPairLeft W (affineX W)) (tangentPairRight W (affineX W))
    (tangentPairLeft W (affineY W)) (tangentPairRight W (affineY W))
    (tangentDenominator W) (tangentNumerator W) (clearedPairLeft_equation W)
    (tangentPair_divided_difference W).symm
    (show tangentNumerator W * tangentDenominator W =
        tangentDenominator W * tangentNumerator W from mul_comm _ _)

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.clearedAdditionCoordinates
#print axioms VasiuICM.WeierstrassCubic.clearedSecantCoordinates
#print axioms VasiuICM.WeierstrassCubic.clearedTangentCoordinates
#print axioms VasiuICM.WeierstrassCubic.clearedSecantCoordinates_equation
#print axioms VasiuICM.WeierstrassCubic.clearedTangentCoordinates_equation
