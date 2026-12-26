import RequestProject.Vasiu.StandardModularPeriodUniformization
import RequestProject.Vasiu.StandardModularFineLevelThreeFieldClassification
import Mathlib.Algebra.Algebra.Hom.Rat

-- Mathlib v4.34: with the project-wide `respectTransparency := false`, instance search
-- here runs away; this file uses the Lean default.
set_option backward.isDefEq.respectTransparency true

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-!
# Ordered level-three marking of the represented period curve

The exact lattice kernel and surjectivity of the copied FLT uniformization
construct the full three-torsion basis from the stored periods (1, period J).
The existing marked field classifier then supplies a point of the fixed
level-three scheme, with the curve and both ordered section equations.

This is a complex-point construction. Principal-level adelic descent,
intrinsic-family comparison, and arithmetic canonicity remain separate.
-/

namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularHodgePeriod
open StandardModularEllipticLattice StandardModularPeriodWeierstrass
noncomputable section

def thirdPeriodPoint (J : HodgeDomain) (m n : ℤ) : (model J).toAffine.Point :=
  uniformizationAddHom J (((m : ℂ) + n * period J) / 3)

theorem period_coefficients_unique (J : HodgeDomain) (a b c d : ℤ)
    (h : (a : ℂ) + b * period J = c + d * period J) : a = c ∧ b = d := by
  have hi := congrArg Complex.im h
  have hb : (b : ℝ) = d := by
    have hh : ((b : ℝ) - d) * (period J).im = 0 := by
      simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im,
        Complex.intCast_re, zero_mul, add_zero, zero_add] at hi
      nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (period_im_ne_zero J))
  have bd : b = d := by exact_mod_cast hb
  refine ⟨?_, bd⟩
  rw [bd] at h
  exact_mod_cast add_right_cancel h

theorem thirdPeriodPoint_eq_zero_iff (J : HodgeDomain) (m n : ℤ) :
    thirdPeriodPoint J m n = 0 ↔ 3 ∣ m ∧ 3 ∣ n := by
  rw [thirdPeriodPoint, uniformizationAddHom_eq_zero_iff]
  change (((m : ℂ) + n * period J) / 3 ∈ periodLattice J) ↔ _
  rw [periodLattice_mem_iff]
  constructor
  · rintro ⟨a, b, h⟩
    have hh : (m : ℂ) + n * period J = (3 * a : ℤ) + (3 * b : ℤ) * period J := by
      push_cast
      calc
        _ = (a * (1 : ℂ) + b * period J) * 3 := (eq_div_iff (by norm_num)).mp h |>.symm
        _ = _ := by ring
    obtain ⟨hm, hn⟩ := period_coefficients_unique J m n (3*a) (3*b) hh
    exact ⟨⟨a, hm⟩, ⟨b, hn⟩⟩
  · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    refine ⟨a, b, ?_⟩
    push_cast
    ring

theorem thirdPeriodPoint_three_nsmul (J : HodgeDomain) (m n : ℤ) :
    3 • thirdPeriodPoint J m n = 0 := by
  rw [thirdPeriodPoint, ← map_nsmul]
  rw [uniformizationAddHom_eq_zero_iff]
  change (3 • (((m : ℂ) + n * period J) / 3)) ∈ periodLattice J
  rw [periodLattice_mem_iff]
  refine ⟨m, n, ?_⟩
  simp only [nsmul_eq_mul]
  ring

theorem thirdPeriodPoint_spans (J : HodgeDomain) (P : (model J).toAffine.Point)
    (hP : 3 • P = 0) : ∃ m n : ℤ, thirdPeriodPoint J m n = P := by
  obtain ⟨z, rfl⟩ := uniformizationAddHom_surjective J P
  rw [← map_nsmul, uniformizationAddHom_eq_zero_iff] at hP
  change 3 • z ∈ periodLattice J at hP
  obtain ⟨m, n, h⟩ := (periodLattice_mem_iff J _).mp hP
  refine ⟨m, n, ?_⟩
  unfold thirdPeriodPoint
  congr 1
  apply (div_eq_iff (by norm_num : (3 : ℂ) ≠ 0)).mpr
  simpa only [mul_one, nsmul_eq_mul, mul_comm] using! h

theorem thirdPeriodPoint_sub (J : HodgeDomain) (m n a b : ℤ) :
    thirdPeriodPoint J m n - thirdPeriodPoint J a b =
      thirdPeriodPoint J (m-a) (n-b) := by
  unfold thirdPeriodPoint
  rw [← map_sub]
  congr 1
  push_cast
  ring

theorem thirdPeriodPoint_eq_iff (J : HodgeDomain) (m n a b : ℤ) :
    thirdPeriodPoint J m n = thirdPeriodPoint J a b ↔
      3 ∣ m-a ∧ 3 ∣ n-b := by
  rw [← sub_eq_zero, thirdPeriodPoint_sub, thirdPeriodPoint_eq_zero_iff]

theorem firstThirdPeriodPoint_order (J : HodgeDomain) :
    addOrderOf (thirdPeriodPoint J 1 0) = 3 := by
  apply (addOrderOf_eq_prime_iff (p := 3)).mpr
  exact ⟨thirdPeriodPoint_three_nsmul J 1 0, by
    simp only [ne_eq, thirdPeriodPoint_eq_zero_iff]; norm_num⟩

theorem secondThirdPeriodPoint_order (J : HodgeDomain) :
    addOrderOf (thirdPeriodPoint J 0 1) = 3 := by
  apply (addOrderOf_eq_prime_iff (p := 3)).mpr
  exact ⟨thirdPeriodPoint_three_nsmul J 0 1, by
    simp only [ne_eq, thirdPeriodPoint_eq_zero_iff]; norm_num⟩

theorem thirdPeriodPoints_distinct (J : HodgeDomain) :
    thirdPeriodPoint J 1 0 ≠ thirdPeriodPoint J 0 1 := by
  simp only [ne_eq, thirdPeriodPoint_eq_iff]
  norm_num

theorem thirdPeriodPoints_not_neg (J : HodgeDomain) :
    thirdPeriodPoint J 1 0 ≠ -thirdPeriodPoint J 0 1 := by
  have hn : -thirdPeriodPoint J 0 1 = thirdPeriodPoint J 0 (-1) := by
    unfold thirdPeriodPoint
    rw [← map_neg]
    congr 1
    push_cast
    ring
  simp only [hn, ne_eq, thirdPeriodPoint_eq_iff]
  norm_num

theorem thirdPeriodPoint_add (J : HodgeDomain) (m n a b : ℤ) :
    thirdPeriodPoint J (m+a) (n+b) =
      thirdPeriodPoint J m n + thirdPeriodPoint J a b := by
  unfold thirdPeriodPoint
  rw [← map_add]
  congr 1
  push_cast
  ring

theorem thirdPeriodPoint_congr (J : HodgeDomain) {m n a b : ℤ}
    (hm : (m : ZMod 3) = a) (hn : (n : ZMod 3) = b) :
    thirdPeriodPoint J m n = thirdPeriodPoint J a b := by
  rw [thirdPeriodPoint_eq_iff]
  constructor
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd (m-a) 3).mp
    rw [Int.cast_sub, hm, sub_self]
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd (n-b) 3).mp
    rw [Int.cast_sub, hn, sub_self]

/-- The actual subgroup of points killed by three. -/
def periodThreeTorsion (J : HodgeDomain) : AddSubgroup (model J).toAffine.Point where
  carrier := {P | 3 • P = 0}
  zero_mem' := smul_zero _
  add_mem' hP hQ := by
    simp only [Set.mem_setOf_eq] at hP hQ ⊢
    rw [nsmul_add, hP, hQ, add_zero]
  neg_mem' hP := by
    simp only [Set.mem_setOf_eq] at hP ⊢
    rw [neg_nsmul, hP, neg_zero]

def periodThreeTorsionMap (J : HodgeDomain) :
    (ZMod 3 × ZMod 3) →+ periodThreeTorsion J where
  toFun x := ⟨thirdPeriodPoint J x.1.val x.2.val,
    thirdPeriodPoint_three_nsmul J _ _⟩
  map_zero' := by
    apply Subtype.ext
    exact (thirdPeriodPoint_eq_zero_iff J _ _).mpr (by norm_num)
  map_add' x y := by
    apply Subtype.ext
    change thirdPeriodPoint J _ _ = thirdPeriodPoint J _ _ + thirdPeriodPoint J _ _
    rw [← thirdPeriodPoint_add]
    apply thirdPeriodPoint_congr <;> simp

theorem periodThreeTorsionMap_intCast (J : HodgeDomain) (m n : ℤ) :
    (periodThreeTorsionMap J ((m : ZMod 3), (n : ZMod 3))).val =
      thirdPeriodPoint J m n := by
  apply thirdPeriodPoint_congr <;> simp

theorem periodThreeTorsionMap_bijective (J : HodgeDomain) :
    Function.Bijective (periodThreeTorsionMap J) := by
  constructor
  · intro x y h
    have hh := congrArg Subtype.val h
    change thirdPeriodPoint J _ _ = thirdPeriodPoint J _ _ at hh
    obtain ⟨hm, hn⟩ := (thirdPeriodPoint_eq_iff J _ _ _ _).mp hh
    apply Prod.ext
    · have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hm
      have he : x.1 - y.1 = 0 := by simpa using! hc
      exact sub_eq_zero.mp he
    · have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hn
      have he : x.2 - y.2 = 0 := by simpa using! hc
      exact sub_eq_zero.mp he
  · intro P
    obtain ⟨m, n, h⟩ := thirdPeriodPoint_spans J P.val P.property
    refine ⟨((m : ZMod 3), (n : ZMod 3)), ?_⟩
    apply Subtype.ext
    exact (periodThreeTorsionMap_intCast J m n).trans h

/-- The ordered period coordinates give the full three-torsion basis. -/
def periodThreeTorsionEquiv (J : HodgeDomain) :
    (ZMod 3 × ZMod 3) ≃+ periodThreeTorsion J :=
  AddEquiv.ofBijective (periodThreeTorsionMap J) (periodThreeTorsionMap_bijective J)

theorem thirdPeriodPoints_affine (J : HodgeDomain) :
    ∃ x0 y0 x1 y1 : ℂ,
      ∃ hP : (model J).toAffine.Nonsingular x0 y0,
      ∃ hQ : (model J).toAffine.Nonsingular x1 y1,
        WeierstrassCurve.Affine.Point.some _ _ hP = thirdPeriodPoint J 1 0 ∧
        WeierstrassCurve.Affine.Point.some _ _ hQ = thirdPeriodPoint J 0 1 ∧ x1 ≠ x0 := by
  have hp : thirdPeriodPoint J 1 0 ≠ 0 := by
    simp only [ne_eq, thirdPeriodPoint_eq_zero_iff]
    norm_num
  have hq : thirdPeriodPoint J 0 1 ≠ 0 := by
    simp only [ne_eq, thirdPeriodPoint_eq_zero_iff]
    norm_num
  cases hP : thirdPeriodPoint J 1 0 with
  | zero => exact (hp hP).elim
  | @some x0 y0 hPns =>
    cases hQ : thirdPeriodPoint J 0 1 with
    | zero => exact (hq hQ).elim
    | @some x1 y1 hQns =>
      refine ⟨x0, y0, x1, y1, hPns, hQns, rfl, rfl, ?_⟩
      intro hx
      obtain hy | hy := WeierstrassCurve.Affine.Y_eq_of_X_eq hPns.1 hQns.1 hx.symm
      · apply thirdPeriodPoints_distinct J
        rw [hP, hQ]
        cases hx
        cases hy
        rfl
      · apply thirdPeriodPoints_not_neg J
        rw [hP, hQ, WeierstrassCurve.Affine.Point.neg_some]
        cases hx
        cases hy
        rfl

open StandardModularFineLevelThreeScheme WeierstrassCurve

theorem exists_markedPeriodClassifyingMap (J : HodgeDomain) :
    ∃ phi : CoordinateRing →ₐ[ℚ] ℂ,
      ∃ V : VariableChange ℂ, ∃ x0 y0 x1 y1 : ℂ,
      ∃ hP : (model J).toAffine.Nonsingular x0 y0,
      ∃ hQ : (model J).toAffine.Nonsingular x1 y1,
        Affine.Point.some _ _ hP = thirdPeriodPoint J 1 0 ∧
        Affine.Point.some _ _ hQ = thirdPeriodPoint J 0 1 ∧
        V • model J = fibreCurve phi ∧
        variableChangeX V x0 = 0 ∧ variableChangeY V x0 y0 = 0 ∧
        variableChangeX V x1 = phi c ∧ variableChangeY V x1 y1 = phi (b+c) := by
  obtain ⟨x0, y0, x1, y1, hP, hQ, hp, hq, hx⟩ := thirdPeriodPoints_affine J
  have hd : (model J).Δ ≠ 0 :=
    (periodPair_discriminantNeZero J).weierstrassCurveFLT_Δ_ne_zero
  obtain ⟨p, ⟨had, V, hV, hpx, hpy, hqx, hqy⟩, _⟩ :=
    existsUnique_param_of_levelThreeBasis hd hP
      (hp ▸ firstThirdPeriodPoint_order J) hQ (hq ▸ secondThirdPeriodPoint_order J) hx
  let phi := (paramHom p.1 p.2 had.rel had.gamma_ne had.a3_ne had.smooth_ne).toRatAlgHom
  refine ⟨phi, V, x0, y0, x1, y1, hP, hQ, hp, hq, ?_, hpx, hpy, ?_, ?_⟩
  · exact hV.trans (paramCurve_eq_fibreCurve p.1 p.2 had.rel had.gamma_ne
      had.a3_ne had.smooth_ne).symm
  · exact hqx.trans (paramCurve_sections p.1 p.2 had.rel had.gamma_ne
      had.a3_ne had.smooth_ne).1.symm
  · exact hqy.trans (paramCurve_sections p.1 p.2 had.rel had.gamma_ne
      had.a3_ne had.smooth_ne).2.symm

/-- The fixed scheme point classifying the ordered one-third-period marking. -/
def markedPeriodClassifyingMap (J : HodgeDomain) : CoordinateRing →ₐ[ℚ] ℂ :=
  (exists_markedPeriodClassifyingMap J).choose

theorem markedPeriodClassifyingMap_spec (J : HodgeDomain) :
    ∃ V : VariableChange ℂ, ∃ x0 y0 x1 y1 : ℂ,
      ∃ hP : (model J).toAffine.Nonsingular x0 y0,
      ∃ hQ : (model J).toAffine.Nonsingular x1 y1,
        Affine.Point.some _ _ hP = thirdPeriodPoint J 1 0 ∧
        Affine.Point.some _ _ hQ = thirdPeriodPoint J 0 1 ∧
        V • model J = fibreCurve (markedPeriodClassifyingMap J) ∧
        variableChangeX V x0 = 0 ∧ variableChangeY V x0 y0 = 0 ∧
        variableChangeX V x1 = markedPeriodClassifyingMap J c ∧
        variableChangeY V x1 y1 = markedPeriodClassifyingMap J (b+c) :=
  (exists_markedPeriodClassifyingMap J).choose_spec

end
end VasiuICM.StandardModularPeriodUniformization
