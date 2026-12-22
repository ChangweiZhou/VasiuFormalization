import RequestProject.Vasiu.WeierstrassCubicTriplingUnitZ
import RequestProject.Vasiu.WeierstrassCubicZRegularity

/-! # The exact projective target-cubic relation for tripling

The equation is first proved after localizing the actual formal cubic quotient
at its regular Z coordinate, then descended by injectivity. Evaluation of that
quotient proves the equation at every point over every commutative ring,
including points with nonunit or nilpotent Z.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic.Tripling

open MvPolynomial

universe u
variable {A : Type u} [CommRing A]

/-- The homogeneous tripling coordinates satisfy the target cubic whenever the
source coordinates satisfy the source cubic, over an arbitrary commutative ring. -/
theorem cubic_relation (a1 a3 x y z : A)
    (h : y ^ 2 * z + a1 * x * y * z + a3 * y * z ^ 2 = x ^ 3) :
    hy a1 a3 x y z ^ 2 * hz a1 a3 x y z +
      a1 * hx a1 a3 x y z * hy a1 a3 x y z * hz a1 a3 x y z +
      a3 * hy a1 a3 x y z * hz a1 a3 x y z ^ 2 = hx a1 a3 x y z ^ 3 := by
  let W : WeierstrassCurve A := ⟨a1, 0, a3, 0, 0⟩
  let Q := CoordinateRing W
  let q : PolynomialRing (A := A) →ₐ[A] Q := quotientMap W
  let Z : Q := q (X 2)
  let L := Localization.Away Z
  let ι : Q →+* L := algebraMap Q L
  have hq : q (X 1) ^ 2 * q (X 2) + q (C a1) * q (X 0) * q (X 1) * q (X 2) +
      q (C a3) * q (X 1) * q (X 2) ^ 2 = q (X 0) ^ 3 := by
    have hc : q W.toProjective.polynomial = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    simpa [W, WeierstrassCurve.Projective.polynomial, sub_eq_zero] using! hc
  have hl : ι (q (X 1)) ^ 2 * ι (q (X 2)) +
      ι (q (C a1)) * ι (q (X 0)) * ι (q (X 1)) * ι (q (X 2)) +
      ι (q (C a3)) * ι (q (X 1)) * ι (q (X 2)) ^ 2 = ι (q (X 0)) ^ 3 := by
    simpa only [map_add, map_mul, map_pow] using! congrArg ι hq
  have hzunit : IsUnit (ι (q (X 2))) :=
    IsLocalization.map_units L (⟨Z, 1, pow_one Z⟩ : Submonoid.powers Z)
  have ht := cubic_relation_of_isUnit_z (ι (q (C a1))) (ι (q (C a3)))
    (ι (q (X 0))) (ι (q (X 1))) (ι (q (X 2))) hl hzunit
  have hformal :
      hy (q (C a1)) (q (C a3)) (q (X 0)) (q (X 1)) (q (X 2)) ^ 2 *
          hz (q (C a1)) (q (C a3)) (q (X 0)) (q (X 1)) (q (X 2)) +
        q (C a1) * hx (q (C a1)) (q (C a3)) (q (X 0)) (q (X 1)) (q (X 2)) *
          hy (q (C a1)) (q (C a3)) (q (X 0)) (q (X 1)) (q (X 2)) *
          hz (q (C a1)) (q (C a3)) (q (X 0)) (q (X 1)) (q (X 2)) +
        q (C a3) * hy (q (C a1)) (q (C a3)) (q (X 0)) (q (X 1)) (q (X 2)) *
          hz (q (C a1)) (q (C a3)) (q (X 0)) (q (X 1)) (q (X 2)) ^ 2 =
        hx (q (C a1)) (q (C a3)) (q (X 0)) (q (X 1)) (q (X 2)) ^ 3 := by
    apply cubic_z_localization_injective W
    simpa only [map_add, map_mul, map_pow, map_hx, map_hy, map_hz] using! ht
  let ev : PolynomialRing (A := A) →+* A := MvPolynomial.eval ![x, y, z]
  have hevF : ev W.toProjective.polynomial = 0 := by
    simpa [ev, W, WeierstrassCurve.Projective.polynomial, sub_eq_zero] using! h
  have hevI : ∀ p ∈ cubicIdeal W, ev p = 0 := by
    intro p hp
    rw [cubicIdeal, Ideal.mem_span_singleton] at hp
    obtain ⟨r, rfl⟩ := hp
    simp only [map_mul, hevF, zero_mul]
  let pointEval : Q →+* A := Ideal.Quotient.lift (cubicIdeal W) ev hevI
  have hev (p : PolynomialRing (A := A)) : pointEval (q p) = ev p := rfl
  have hp := congrArg pointEval hformal
  simp only [map_add, map_mul, map_pow, map_hx, map_hy, map_hz, hev] at hp
  simpa [ev] using! hp

end VasiuICM.WeierstrassCubic.Tripling

#print axioms VasiuICM.WeierstrassCubic.Tripling.cubic_relation
