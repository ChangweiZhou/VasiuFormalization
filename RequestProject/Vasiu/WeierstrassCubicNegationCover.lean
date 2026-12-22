import RequestProject.Vasiu.WeierstrassCubicNegationAlgebra

/-! # A two-chart cover invariant under the actual cubic negation

The denominators are Z and -Y*σ(Y). Both are fixed by the homogeneous
involution, and the latter evaluates to one at [0:1:0].
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open MvPolynomial AlgebraicGeometry

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

@[simp] theorem negCoordinateEquiv_involutive (a : CoordinateRing W) :
    negCoordinateEquiv W (negCoordinateEquiv W a) = a :=
  negCoordinateHom_involutive W a

@[simp] theorem negCoordinateEquiv_z : negCoordinateEquiv W (z W) = z W := by
  change quotientMap W (negPolynomial W (X 2)) = quotientMap W (X 2)
  simp [negPolynomial, negVariables]

theorem negCoordinateEquiv_y :
    negCoordinateEquiv W (coord W 1) = -coord W 1 -
      quotientMap W (C W.a₁) * coord W 0 - quotientMap W (C W.a₃) * coord W 2 := by
  change quotientMap W (negPolynomial W (X 1)) = _
  simp [negPolynomial, negVariables, coord]

def negationDenom : CoordinateRing W :=
  -coord W 1 * negCoordinateEquiv W (coord W 1)

theorem negationDenom_mem_degree : negationDenom W ∈ degree W 2 := by
  exact SetLike.mul_mem_graded (neg_mem (coord_mem_degree W 1))
    (negCoordinate_mem_degree W 1 _ (coord_mem_degree W 1))

@[simp] theorem negCoordinateEquiv_negationDenom :
    negCoordinateEquiv W (negationDenom W) = negationDenom W := by
  simp only [negationDenom, map_mul, map_neg, negCoordinateEquiv_involutive]
  ring

private theorem x_mem_of_z_mem (p : projectiveScheme W)
    (hz : coord W 2 ∈ p.asHomogeneousIdeal) : coord W 0 ∈ p.asHomogeneousIdeal := by
  apply p.isPrime.mem_of_pow_mem 3
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have hzq : Ideal.Quotient.mk p.asHomogeneousIdeal.toIdeal
      (quotientMap W (X (2 : Fin 3))) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
  have hf : quotientMap W W.toProjective.polynomial = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have h := congrArg (Ideal.Quotient.mk p.asHomogeneousIdeal.toIdeal) hf
  simp only [WeierstrassCurve.Projective.polynomial, map_add, map_sub, map_mul,
    map_pow, map_zero, hzq, zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero, zero_sub, neg_eq_zero] at h
  simpa only [map_pow, coord] using! h

/-- The actual invariant denominators give an open cover, in every characteristic. -/
theorem negation_basicOpen_cover :
    Proj.basicOpen (degree W) (z W) ⊔
      Proj.basicOpen (degree W) (negationDenom W) = ⊤ := by
  apply top_le_iff.mp
  intro p _
  change coord W 2 ∉ p.asHomogeneousIdeal ∨ negationDenom W ∉ p.asHomogeneousIdeal
  by_contra h
  push_neg at h
  have hx := x_mem_of_z_mem W p h.1
  have hy : coord W 1 ∉ p.asHomogeneousIdeal := by
    have hp : p ∈ Proj.basicOpen (degree W) (WeierstrassCubicYChart.y W) ⊔
        Proj.basicOpen (degree W) (z W) := by
      rw [y_z_basicOpen_cover]
      trivial
    exact hp.resolve_right (not_not.mpr h.1)
  have hn : negCoordinateEquiv W (coord W 1) ∈ p.asHomogeneousIdeal := by
    have hm := p.isPrime.mem_or_mem h.2
    exact hm.resolve_left (fun hny => by
      apply hy
      have ht := p.asHomogeneousIdeal.toIdeal.neg_mem hny
      simpa only [neg_neg] using! ht)
  have hxq : Ideal.Quotient.mk p.asHomogeneousIdeal.toIdeal (coord W 0) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hzq : Ideal.Quotient.mk p.asHomogeneousIdeal.toIdeal (coord W 2) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr h.1
  have hnq : Ideal.Quotient.mk p.asHomogeneousIdeal.toIdeal
      (negCoordinateEquiv W (coord W 1)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hn
  rw [negCoordinateEquiv_y, map_sub, map_sub, map_neg, map_mul, map_mul,
    hxq, hzq, mul_zero, mul_zero, sub_zero, sub_zero, neg_eq_zero] at hnq
  exact hy (Ideal.Quotient.eq_zero_iff_mem.mp hnq)

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.negation_basicOpen_cover
