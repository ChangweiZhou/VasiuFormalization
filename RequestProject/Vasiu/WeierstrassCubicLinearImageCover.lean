import RequestProject.Vasiu.WeierstrassCubicChartCover

/-! # The actual chart cover after an upper-triangular variable change

On the original cubic, a homogeneous prime containing Z also contains X.
Thus replacing Y by a unit multiple of Y plus multiples of X and Z preserves
the two-open cover with Z. This proves the denominator-cover input needed by
the actual general variable-change projective isomorphism.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open MvPolynomial AlgebraicGeometry WeierstrassCubicYChart

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- The original cubic equation forces X into every homogeneous prime over Z. -/
theorem x_mem_of_z_mem (p : projectiveScheme W)
    (hz : z W ∈ p.asHomogeneousIdeal) : coord W 0 ∈ p.asHomogeneousIdeal := by
  apply p.isPrime.mem_of_pow_mem 3
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have hzq : Ideal.Quotient.mk p.asHomogeneousIdeal.toIdeal
      (quotientMap W (X (2 : Fin 3))) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hz
  have hf : quotientMap W W.toProjective.polynomial = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have h := congrArg (Ideal.Quotient.mk p.asHomogeneousIdeal.toIdeal) hf
  simp only [WeierstrassCurve.Projective.polynomial, map_add, map_sub, map_mul,
    map_pow, map_zero, hzq, zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0), mul_zero, zero_mul, add_zero,
    zero_add, zero_sub, neg_eq_zero] at h
  simpa only [map_pow, coord] using! h

/-- The transformed Y denominator and the unchanged Z denominator cover the
actual projective cubic over any commutative coefficient ring. -/
theorem linear_y_z_basicOpen_cover (a b c : CoordinateRing W) (ha : IsUnit a) :
    Proj.basicOpen (degree W) (a * y W + b * coord W 0 + c * z W) ⊔
      Proj.basicOpen (degree W) (z W) = ⊤ := by
  apply top_le_iff.mp
  intro p _
  change (a * y W + b * coord W 0 + c * z W) ∉ p.asHomogeneousIdeal ∨
    z W ∉ p.asHomogeneousIdeal
  by_contra h
  push_neg at h
  have hx := x_mem_of_z_mem W p h.2
  have hay : a * y W ∈ p.asHomogeneousIdeal := by
    have hz' := p.asHomogeneousIdeal.toIdeal.mul_mem_left c h.2
    have hx' := p.asHomogeneousIdeal.toIdeal.mul_mem_left b hx
    have hm := p.asHomogeneousIdeal.toIdeal.sub_mem
      (p.asHomogeneousIdeal.toIdeal.sub_mem h.1 hz') hx'
    simpa only [add_sub_cancel_right] using! hm
  have hy : y W ∈ p.asHomogeneousIdeal := by
    rcases ha with ⟨a, rfl⟩
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using!
      p.asHomogeneousIdeal.toIdeal.mul_mem_left (↑a⁻¹ : CoordinateRing W) hay
  have hp : p ∈ Proj.basicOpen (degree W) (y W) ⊔
      Proj.basicOpen (degree W) (z W) := by
    rw [y_z_basicOpen_cover]
    trivial
  rcases hp with hp | hp
  · exact hp hy
  · exact hp h.2

end VasiuICM.WeierstrassCubic

#check VasiuICM.WeierstrassCubic.linear_y_z_basicOpen_cover
