import RequestProject.Vasiu.WeierstrassCubicTriplingCoordinates

/-! # The tripling target equation where the source Z coordinate is a unit

This uses only the accepted affine formula and degree-nine scaling identities.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic.Tripling

open TripleFormula

universe u
variable {A : Type u} [CommRing A]

theorem cubic_relation_of_isUnit_z (a1 a3 x y z : A)
    (h : y ^ 2 * z + a1 * x * y * z + a3 * y * z ^ 2 = x ^ 3)
    (hzunit : IsUnit z) :
    hy a1 a3 x y z ^ 2 * hz a1 a3 x y z +
      a1 * hx a1 a3 x y z * hy a1 a3 x y z * hz a1 a3 x y z +
      a3 * hy a1 a3 x y z * hz a1 a3 x y z ^ 2 = hx a1 a3 x y z ^ 3 := by
  obtain ⟨w, hw⟩ := hzunit.exists_left_inv
  have hwz : z * w = 1 := by simpa only [mul_comm] using! hw
  have hc (r : A) : z * (w * r) = r := by rw [← mul_assoc, hwz, one_mul]
  have ha : (w * y) ^ 2 + a1 * (w * x) * (w * y) + a3 * (w * y) = (w * x) ^ 3 := by
    linear_combination w ^ 3 * h -
      (w ^ 2 * (y ^ 2 + a1 * x * y) + a3 * w * y * (w * z + 1)) * hw
  have ht : hy a1 a3 (w * x) (w * y) 1 ^ 2 * hz a1 a3 (w * x) (w * y) 1 +
      a1 * hx a1 a3 (w * x) (w * y) 1 * hy a1 a3 (w * x) (w * y) 1 *
        hz a1 a3 (w * x) (w * y) 1 +
      a3 * hy a1 a3 (w * x) (w * y) 1 * hz a1 a3 (w * x) (w * y) 1 ^ 2 =
        hx a1 a3 (w * x) (w * y) 1 ^ 3 := by
    simp only [hx_affine a1 a3 (w * x) (w * y) ha,
      hy_affine a1 a3 (w * x) (w * y) ha, hz_affine a1 a3 (w * x) (w * y) ha]
    linear_combination psi3 a1 a3 (w * x) ^ 3 * affine_cubic_relation a1 a3 (w * x) (w * y) ha
  have hxs : hx a1 a3 x y z = z ^ 9 * hx a1 a3 (w * x) (w * y) 1 := by
    simpa only [hc, mul_one] using! hx_scale a1 a3 (w * x) (w * y) 1 z
  have hys : hy a1 a3 x y z = z ^ 9 * hy a1 a3 (w * x) (w * y) 1 := by
    simpa only [hc, mul_one] using! hy_scale a1 a3 (w * x) (w * y) 1 z
  have hzs : hz a1 a3 x y z = z ^ 9 * hz a1 a3 (w * x) (w * y) 1 := by
    simpa only [hc, mul_one] using! hz_scale a1 a3 (w * x) (w * y) 1 z
  simp only [hxs, hys, hzs]
  linear_combination z ^ 27 * ht

end VasiuICM.WeierstrassCubic.Tripling

#print axioms VasiuICM.WeierstrassCubic.Tripling.cubic_relation_of_isUnit_z
