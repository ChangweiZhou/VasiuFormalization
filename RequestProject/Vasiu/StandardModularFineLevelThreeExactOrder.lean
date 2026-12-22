import RequestProject.Vasiu.StandardModularFineLevelThreeScheme
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Module.Torsion.Basic

namespace VasiuICM
namespace StandardModularFineLevelThreeScheme

/-- The first fixed level-three section is an actual nonsingular affine point
of the universal elliptic curve. -/
theorem firstLevelPoint_nonsingular :
    universalCurve.toAffine.Nonsingular firstLevelPoint.1 firstLevelPoint.2 := by
  letI : universalCurve.IsElliptic := universalCurve_isElliptic
  exact WeierstrassCurve.Affine.equation_iff_nonsingular.mp firstLevelPoint_onCurve

/-- The second fixed level-three section is an actual nonsingular affine point
of the universal elliptic curve. -/
theorem secondLevelPoint_nonsingular :
    universalCurve.toAffine.Nonsingular secondLevelPoint.1 secondLevelPoint.2 := by
  letI : universalCurve.IsElliptic := universalCurve_isElliptic
  exact WeierstrassCurve.Affine.equation_iff_nonsingular.mp secondLevelPoint_onCurve

/-- Every specialization of the fixed universal curve to a nonzero ring is
still elliptic.  This is the discriminant-unit base-change step needed before
the fixed level sections can be interpreted as points in geometric fibres. -/
theorem universalCurve_map_isElliptic
    {S : Type*} [CommRing S] [Nontrivial S]
    (f : CoordinateRing →+* S) :
    (universalCurve.map f).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  have hΔ : IsUnit universalCurve.Δ := by
    rw [← WeierstrassCurve.isElliptic_iff]
    exact universalCurve_isElliptic
  simpa using! hΔ.map f

/-- The first fixed level section remains nonsingular at every field-valued
point of the explicit fine-level-three base. -/
theorem firstLevelPoint_map_nonsingular
    {K : Type*} [Field K] (f : CoordinateRing →+* K) :
    (universalCurve.map f).toAffine.Nonsingular
      (f firstLevelPoint.1) (f firstLevelPoint.2) := by
  letI : (universalCurve.map f).IsElliptic := universalCurve_map_isElliptic f
  exact WeierstrassCurve.Affine.equation_iff_nonsingular.mp
    (firstLevelPoint_onCurve.map f)

/-- The second fixed level section remains nonsingular at every field-valued
point of the explicit fine-level-three base. -/
theorem secondLevelPoint_map_nonsingular
    {K : Type*} [Field K] (f : CoordinateRing →+* K) :
    (universalCurve.map f).toAffine.Nonsingular
      (f secondLevelPoint.1) (f secondLevelPoint.2) := by
  letI : (universalCurve.map f).IsElliptic := universalCurve_map_isElliptic f
  exact WeierstrassCurve.Affine.equation_iff_nonsingular.mp
    (secondLevelPoint_onCurve.map f)

/-- The first fixed section remains on the three-division locus after every
field-valued specialization of the explicit fine-level-three base. -/
theorem firstLevelPoint_map_psiThree
    {K : Type*} [Field K] (f : CoordinateRing →+* K) :
    (universalCurve.map f).Ψ₃.eval (f firstLevelPoint.1) = 0 := by
  simpa [WeierstrassCurve.map_Ψ₃]
    using congrArg f firstLevelPoint_psiThree

/-- The second fixed section remains on the three-division locus after every
field-valued specialization of the explicit fine-level-three base. -/
theorem secondLevelPoint_map_psiThree
    {K : Type*} [Field K] (f : CoordinateRing →+* K) :
    (universalCurve.map f).Ψ₃.eval (f secondLevelPoint.1) = 0 := by
  simpa [WeierstrassCurve.map_Ψ₃]
    using congrArg f secondLevelPoint_psiThree

/-- On a generalized Weierstrass curve, the third division polynomial is the
cross-multiplied difference between the original and doubled x-coordinates. -/
theorem psiThree_eval_eq_x_mul_denom_sq_sub_phiTwo
    {K : Type*} [CommRing K] (W : WeierstrassCurve K) {x y : K}
    (hxy : W.toAffine.Equation x y) :
    W.Ψ₃.eval x =
      x * (2 * y + W.a₁ * x + W.a₃) ^ 2 -
        (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) := by
  rw [WeierstrassCurve.Affine.equation_iff] at hxy
  change y ^ 2 + W.a₁ * x * y + W.a₃ * y =
    x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ at hxy
  simp [WeierstrassCurve.Ψ₃, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]
  linear_combination -4 * x * hxy

/-- A nonsingular affine zero of the third division polynomial is annihilated
by three in the elliptic-curve group.  The proof first rules out a vertical
tangent from nonsingularity, identifies the doubled x-coordinate with the
original one, and then uses the two possible y-coordinates above a fixed x. -/
theorem three_nsmul_some_eq_zero_of_psiThree_eval_eq_zero
    {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic]
    {x y : K} (hxy : W.toAffine.Nonsingular x y)
    (hpsi : W.Ψ₃.eval x = 0) :
    3 • WeierstrassCurve.Affine.Point.some _ _ hxy = 0 := by
  have heq : W.toAffine.Equation x y :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mpr hxy
  have hphi :
      x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ =
        x * (2 * y + W.a₁ * x + W.a₃) ^ 2 := by
    have h := psiThree_eval_eq_x_mul_denom_sq_sub_phiTwo W heq
    rw [hpsi] at h
    linear_combination h
  have heq' := heq
  rw [WeierstrassCurve.Affine.equation_iff] at heq'
  change y ^ 2 + W.a₁ * x * y + W.a₃ * y =
    x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ at heq'
  have hcore :
      (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) ^ 2 +
          W.a₁ * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) *
            (2 * y + W.a₁ * x + W.a₃) -
          (W.a₂ + 3 * x) * (2 * y + W.a₁ * x + W.a₃) ^ 2 = 0 := by
    rw [WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈] at hphi
    linear_combination hphi -
      (W.a₁ ^ 2 + 4 * W.a₂ + 8 * x) * heq'
  have hden : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    intro hd
    have hnum : 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y = 0 := by
      rw [hd, mul_zero, zero_pow (by norm_num : (2 : Nat) ≠ 0),
        mul_zero, sub_zero, add_zero] at hcore
      exact sq_eq_zero_iff.mp hcore
    rw [WeierstrassCurve.Affine.nonsingular_iff'] at hxy
    rcases hxy.2 with hnum_ne | hden_ne
    · apply hnum_ne
      linear_combination -hnum
    · exact hden_ne hd
  have hy : y ≠ W.toAffine.negY x y := by
    intro h
    apply hden
    rw [WeierstrassCurve.Affine.negY] at h
    linear_combination h
  have hslope := W.toAffine.slope_of_Y_ne (x₁ := x) (x₂ := x)
    (y₁ := y) (y₂ := y) rfl hy
  change W.toAffine.slope x x y y =
    (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) /
      (y - W.toAffine.negY x y) at hslope
  have hsub : y - W.toAffine.negY x y =
      2 * y + W.a₁ * x + W.a₃ := by
    rw [WeierstrassCurve.Affine.negY]
    ring
  have hslope_mul :
      W.toAffine.slope x x y y * (2 * y + W.a₁ * x + W.a₃) =
        3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
    rw [hslope, hsub, div_mul_cancel₀ _ hden]
  have hxdouble :
      W.toAffine.addX x x (W.toAffine.slope x x y y) = x := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hden)
    rw [WeierstrassCurve.Affine.addX]
    change (2 * y + W.a₁ * x + W.a₃) ^ 2 *
        (W.toAffine.slope x x y y ^ 2 +
          W.a₁ * W.toAffine.slope x x y y - W.a₂ - x - x) =
      (2 * y + W.a₁ * x + W.a₃) ^ 2 * x
    calc
      (2 * y + W.a₁ * x + W.a₃) ^ 2 *
          (W.toAffine.slope x x y y ^ 2 +
            W.a₁ * W.toAffine.slope x x y y - W.a₂ - x - x) =
          (W.toAffine.slope x x y y *
              (2 * y + W.a₁ * x + W.a₃)) ^ 2 +
            W.a₁ * (W.toAffine.slope x x y y *
              (2 * y + W.a₁ * x + W.a₃)) *
                (2 * y + W.a₁ * x + W.a₃) -
            (W.a₂ + 2 * x) * (2 * y + W.a₁ * x + W.a₃) ^ 2 := by ring
      _ = (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) ^ 2 +
            W.a₁ * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) *
              (2 * y + W.a₁ * x + W.a₃) -
            (W.a₂ + 2 * x) * (2 * y + W.a₁ * x + W.a₃) ^ 2 := by
              rw [hslope_mul]
      _ = (2 * y + W.a₁ * x + W.a₃) ^ 2 * x := by
            linear_combination hcore
  let hdoubled := W.toAffine.nonsingular_add hxy hxy
    (fun h ↦ hy h.2)
  have hcases :
      WeierstrassCurve.Affine.Point.some _ _ hxy +
            WeierstrassCurve.Affine.Point.some _ _ hxy =
          WeierstrassCurve.Affine.Point.some _ _ hxy ∨
        WeierstrassCurve.Affine.Point.some _ _ hxy +
            WeierstrassCurve.Affine.Point.some _ _ hxy =
          -WeierstrassCurve.Affine.Point.some _ _ hxy := by
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy]
    rcases WeierstrassCurve.Affine.Y_eq_of_X_eq
        hdoubled.1 hxy.1 hxdouble with hY | hY
    · left
      rw [WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨hxdouble, hY⟩
    · right
      rw [WeierstrassCurve.Affine.Point.neg_some,
        WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨hxdouble, hY⟩
  rcases hcases with hsame | hneg
  · have hpzero : WeierstrassCurve.Affine.Point.some _ _ hxy = 0 := by
      apply add_right_cancel (b := WeierstrassCurve.Affine.Point.some _ _ hxy)
      rw [zero_add]
      exact hsame
    exact (WeierstrassCurve.Affine.Point.some_ne_zero hxy hpzero).elim
  · calc
      3 • WeierstrassCurve.Affine.Point.some _ _ hxy =
          2 • WeierstrassCurve.Affine.Point.some _ _ hxy +
            WeierstrassCurve.Affine.Point.some _ _ hxy := by
              rw [show (3 : Nat) = Nat.succ 2 by rfl, succ_nsmul]
      _ = (WeierstrassCurve.Affine.Point.some _ _ hxy +
            WeierstrassCurve.Affine.Point.some _ _ hxy) +
              WeierstrassCurve.Affine.Point.some _ _ hxy := by
                rw [two_nsmul]
      _ = -WeierstrassCurve.Affine.Point.some _ _ hxy +
            WeierstrassCurve.Affine.Point.some _ _ hxy := by rw [hneg]
      _ = 0 := neg_add_cancel _

/-- Conversely, a nonsingular affine point annihilated by three has
x-coordinate a zero of the third division polynomial.  Together with
`three_nsmul_some_eq_zero_of_psiThree_eval_eq_zero`, this identifies the
nonzero geometric three-torsion with the nonsingular points above `Ψ₃`. -/
theorem psiThree_eval_eq_zero_of_three_nsmul_some_eq_zero
    {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic]
    {x y : K} (hxy : W.toAffine.Nonsingular x y)
    (hthree : 3 • WeierstrassCurve.Affine.Point.some _ _ hxy = 0) :
    W.Ψ₃.eval x = 0 := by
  have heq : W.toAffine.Equation x y :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mpr hxy
  have heq' := heq
  rw [WeierstrassCurve.Affine.equation_iff] at heq'
  change y ^ 2 + W.a₁ * x * y + W.a₃ * y =
    x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ at heq'
  have htwo :
      2 • WeierstrassCurve.Affine.Point.some _ _ hxy =
        -WeierstrassCurve.Affine.Point.some _ _ hxy := by
    rw [eq_neg_iff_add_eq_zero]
    calc
      2 • WeierstrassCurve.Affine.Point.some _ _ hxy +
          WeierstrassCurve.Affine.Point.some _ _ hxy =
          (2 + 1) • WeierstrassCurve.Affine.Point.some _ _ hxy := by
            rw [add_nsmul, one_nsmul]
      _ = 3 • WeierstrassCurve.Affine.Point.some _ _ hxy := by norm_num
      _ = 0 := hthree
  have hy : y ≠ W.toAffine.negY x y := by
    intro hy_eq
    have hneg :
        -WeierstrassCurve.Affine.Point.some _ _ hxy =
          WeierstrassCurve.Affine.Point.some _ _ hxy := by
      rw [WeierstrassCurve.Affine.Point.neg_some,
        WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨rfl, hy_eq.symm⟩
    have hadd :
        WeierstrassCurve.Affine.Point.some _ _ hxy +
            WeierstrassCurve.Affine.Point.some _ _ hxy =
          WeierstrassCurve.Affine.Point.some _ _ hxy := by
      rw [← two_nsmul, htwo, hneg]
    have hcancel :
        WeierstrassCurve.Affine.Point.some _ _ hxy +
            WeierstrassCurve.Affine.Point.some _ _ hxy =
          WeierstrassCurve.Affine.Point.some _ _ hxy + 0 := by
      rw [add_zero]
      exact hadd
    exact WeierstrassCurve.Affine.Point.some_ne_zero hxy
      (add_left_cancel hcancel)
  have hden : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    intro hden_zero
    apply hy
    rw [WeierstrassCurve.Affine.negY]
    linear_combination hden_zero
  have hslope := W.toAffine.slope_of_Y_ne (x₁ := x) (x₂ := x)
    (y₁ := y) (y₂ := y) rfl hy
  change W.toAffine.slope x x y y =
    (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) /
      (y - W.toAffine.negY x y) at hslope
  have hsub : y - W.toAffine.negY x y =
      2 * y + W.a₁ * x + W.a₃ := by
    rw [WeierstrassCurve.Affine.negY]
    ring
  have hslope_mul :
      W.toAffine.slope x x y y * (2 * y + W.a₁ * x + W.a₃) =
        3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
    rw [hslope, hsub, div_mul_cancel₀ _ hden]
  let hdoubled := W.toAffine.nonsingular_add hxy hxy
    (fun h ↦ hy h.2)
  have hxdouble :
      W.toAffine.addX x x (W.toAffine.slope x x y y) = x := by
    have hpoint := htwo
    rw [two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy,
      WeierstrassCurve.Affine.Point.neg_some,
      WeierstrassCurve.Affine.Point.some.injEq] at hpoint
    exact hpoint.1
  have hcore :
      (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) ^ 2 +
          W.a₁ * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) *
            (2 * y + W.a₁ * x + W.a₃) -
          (W.a₂ + 3 * x) * (2 * y + W.a₁ * x + W.a₃) ^ 2 = 0 := by
    calc
      _ = (2 * y + W.a₁ * x + W.a₃) ^ 2 *
          (W.toAffine.addX x x (W.toAffine.slope x x y y) - x) := by
        rw [WeierstrassCurve.Affine.addX, ← hslope_mul]
        ring
      _ = 0 := by rw [hxdouble, sub_self, mul_zero]
  have hphi :
      x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ =
        x * (2 * y + W.a₁ * x + W.a₃) ^ 2 := by
    rw [WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    linear_combination hcore +
      (W.a₁ ^ 2 + 4 * W.a₂ + 8 * x) * heq'
  rw [psiThree_eval_eq_x_mul_denom_sq_sub_phiTwo W heq]
  exact sub_eq_zero.mpr hphi.symm

/-- The first fixed section as an actual point of the specialized elliptic
curve group. -/
noncomputable def firstLevelPointInFiber
    {K : Type*} [Field K] (f : CoordinateRing →+* K) :
    (universalCurve.map f).toAffine.Point :=
  WeierstrassCurve.Affine.Point.some _ _ (firstLevelPoint_map_nonsingular f)

/-- The second fixed section as an actual point of the specialized elliptic
curve group. -/
noncomputable def secondLevelPointInFiber
    {K : Type*} [Field K] (f : CoordinateRing →+* K) :
    (universalCurve.map f).toAffine.Point :=
  WeierstrassCurve.Affine.Point.some _ _ (secondLevelPoint_map_nonsingular f)

theorem firstLevelPointInFiber_ne_zero
    {K : Type*} [Field K] (f : CoordinateRing →+* K) :
    firstLevelPointInFiber f ≠ 0 :=
  WeierstrassCurve.Affine.Point.some_ne_zero _

theorem secondLevelPointInFiber_ne_zero
    {K : Type*} [Field K] (f : CoordinateRing →+* K) :
    secondLevelPointInFiber f ≠ 0 :=
  WeierstrassCurve.Affine.Point.some_ne_zero _

/-- The first fixed level section is annihilated by three in every
field-valued fibre. -/
theorem firstLevelPointInFiber_three_nsmul
    {K : Type*} [Field K] [DecidableEq K]
    (f : CoordinateRing →+* K) :
    3 • firstLevelPointInFiber f = 0 := by
  letI : (universalCurve.map f).IsElliptic := universalCurve_map_isElliptic f
  exact three_nsmul_some_eq_zero_of_psiThree_eval_eq_zero
    (universalCurve.map f) (firstLevelPoint_map_nonsingular f)
      (firstLevelPoint_map_psiThree f)

/-- The second fixed level section is annihilated by three in every
field-valued fibre. -/
theorem secondLevelPointInFiber_three_nsmul
    {K : Type*} [Field K] [DecidableEq K]
    (f : CoordinateRing →+* K) :
    3 • secondLevelPointInFiber f = 0 := by
  letI : (universalCurve.map f).IsElliptic := universalCurve_map_isElliptic f
  exact three_nsmul_some_eq_zero_of_psiThree_eval_eq_zero
    (universalCurve.map f) (secondLevelPoint_map_nonsingular f)
      (secondLevelPoint_map_psiThree f)

/-- A nonzero point killed by three cannot already be killed by two.  This is
the elementary group-theoretic step needed to promote nonvanishing of a
level-three section to fibrewise exact order three. -/
theorem two_nsmul_ne_zero_of_three_nsmul_eq_zero
    {A : Type*} [AddGroup A] {x : A}
    (hx : x ≠ 0) (hthree : 3 • x = 0) :
    2 • x ≠ 0 := by
  intro htwo
  apply hx
  have hthree' : 2 • x + x = 0 := by
    simpa only [succ_nsmul] using! hthree
  simpa only [htwo, zero_add] using! hthree'

/-- For a nonzero point killed by three, no positive smaller natural scalar
kills it.  This is the exact low-degree condition in fibrewise order three. -/
theorem nsmul_ne_zero_of_pos_of_lt_three
    {A : Type*} [AddGroup A] {x : A}
    (hx : x ≠ 0) (hthree : 3 • x = 0)
    {n : Nat} (hnpos : 0 < n) (hnlt : n < 3) :
    n • x ≠ 0 := by
  have hn : n = 1 ∨ n = 2 := by omega
  rcases hn with rfl | rfl
  · simpa using! hx
  · exact two_nsmul_ne_zero_of_three_nsmul_eq_zero hx hthree

/-- A nonzero additive-group point annihilated by three has additive order
exactly three. -/
theorem addOrderOf_eq_three_of_ne_zero_of_three_nsmul_eq_zero
    {A : Type*} [AddGroup A] {x : A}
    (hx : x ≠ 0) (hthree : 3 • x = 0) :
    addOrderOf x = 3 := by
  rw [addOrderOf_eq_iff (by norm_num)]
  exact ⟨hthree, fun n hnlt hnpos ↦
    nsmul_ne_zero_of_pos_of_lt_three hx hthree hnpos hnlt⟩

/-- The first fixed level section has additive order exactly three in every
field-valued fibre. -/
theorem firstLevelPointInFiber_addOrderOf_eq_three
    {K : Type*} [Field K] [DecidableEq K]
    (f : CoordinateRing →+* K) :
    addOrderOf (firstLevelPointInFiber f) = 3 :=
  addOrderOf_eq_three_of_ne_zero_of_three_nsmul_eq_zero
    (firstLevelPointInFiber_ne_zero f) (firstLevelPointInFiber_three_nsmul f)

/-- The second fixed level section has additive order exactly three in every
field-valued fibre. -/
theorem secondLevelPointInFiber_addOrderOf_eq_three
    {K : Type*} [Field K] [DecidableEq K]
    (f : CoordinateRing →+* K) :
    addOrderOf (secondLevelPointInFiber f) = 3 :=
  addOrderOf_eq_three_of_ne_zero_of_three_nsmul_eq_zero
    (secondLevelPointInFiber_ne_zero f) (secondLevelPointInFiber_three_nsmul f)

/-- The inverted coordinate `c` stays nonzero at every field-valued point of
the fixed fine-level-three base. -/
theorem map_c_ne_zero
    {K : Type*} [Field K] (f : CoordinateRing →+* K) :
    f c ≠ 0 :=
  (c_isUnit.map f).ne_zero

/-- The two fixed level sections remain distinct in every field-valued
fibre.  Their x-coordinates differ by the specialized unit `c`. -/
theorem firstLevelPointInFiber_ne_secondLevelPointInFiber
    {K : Type*} [Field K] (f : CoordinateRing →+* K) :
    firstLevelPointInFiber f ≠ secondLevelPointInFiber f := by
  intro h
  change WeierstrassCurve.Affine.Point.some _ _ (firstLevelPoint_map_nonsingular f) =
    WeierstrassCurve.Affine.Point.some _ _ (secondLevelPoint_map_nonsingular f) at h
  injection h with hx hy
  exact map_c_ne_zero f (by simpa [firstLevelPoint, secondLevelPoint] using! hx.symm)

/-- The first fixed level section is not the negative of the second in any
field-valued fibre.  Negation preserves x-coordinates, so the specialized
unit `c` again separates the two points. -/
theorem firstLevelPointInFiber_ne_neg_secondLevelPointInFiber
    {K : Type*} [Field K] (f : CoordinateRing →+* K) :
    firstLevelPointInFiber f ≠ -secondLevelPointInFiber f := by
  intro h
  change WeierstrassCurve.Affine.Point.some _ _ (firstLevelPoint_map_nonsingular f) =
    -WeierstrassCurve.Affine.Point.some _ _ (secondLevelPoint_map_nonsingular f) at h
  rw [WeierstrassCurve.Affine.Point.neg_some] at h
  injection h with hx hy
  exact map_c_ne_zero f (by simpa [firstLevelPoint, secondLevelPoint] using! hx.symm)

/-- Every nonzero natural linear combination of two points annihilated by
three again has exact additive order three.  This packages the order step for
the fibrewise full-level-three basis argument: after division-polynomial
torsion and nonvanishing of a coefficient pair are proved, no separate order
calculation remains. -/
theorem addOrderOf_nsmul_add_nsmul_eq_three
    {A : Type*} [AddCommGroup A] {P Q : A}
    (hP : 3 • P = 0) (hQ : 3 • Q = 0)
    {a b : ℕ} (hne : a • P + b • Q ≠ 0) :
    addOrderOf (a • P + b • Q) = 3 := by
  apply addOrderOf_eq_three_of_ne_zero_of_three_nsmul_eq_zero hne
  calc
    3 • (a • P + b • Q) = a • (3 • P) + b • (3 • Q) := by
      simp only [nsmul_add, ← mul_nsmul]
      rw [mul_comm 3 a, mul_comm 3 b]
    _ = 0 := by rw [hP, hQ, nsmul_zero, nsmul_zero, add_zero]

/-! The remaining geometric input for a full level-three basis is exactly that
the two distinguished points are neither equal nor negatives of one another.
The following finite calculation isolates that input from the fibre-coordinate
argument. -/

theorem finThree_nsmul_add_nsmul_ne_zero
    {G : Type*} [AddCommGroup G] {P Q : G}
    (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hP_three : 3 • P = 0) (hQ_three : 3 • Q = 0)
    (hPQ : P ≠ Q) (hP_negQ : P ≠ -Q)
    (a b : Fin 3) (hab : a ≠ 0 ∨ b ≠ 0) :
    a.val • P + b.val • Q ≠ 0 := by
  have hP_two : P + P = -P := by
    apply eq_neg_of_add_eq_zero_right
    simpa [succ_nsmul, add_assoc] using! hP_three
  have hQ_two : Q + Q = -Q := by
    apply eq_neg_of_add_eq_zero_right
    simpa [succ_nsmul, add_assoc] using! hQ_three
  have hP_add_Q : P + Q ≠ 0 := by
    intro h
    exact hP_negQ (eq_neg_of_add_eq_zero_left h)
  have hP_sub_Q : P + -Q ≠ 0 := by
    simpa [sub_eq_add_neg] using! (sub_ne_zero.mpr hPQ)
  have hnegP_add_Q : -P + Q ≠ 0 := by
    simpa [sub_eq_add_neg, add_comm] using! (sub_ne_zero.mpr hPQ.symm)
  have hnegP_sub_Q : -P + -Q ≠ 0 := by
    simpa [neg_add_rev, add_comm] using! (neg_ne_zero.mpr hP_add_Q)
  fin_cases a <;> fin_cases b <;>
    simp_all [two_nsmul]

/-- Every nonzero coefficient pair over `Fin 3` gives a nonzero linear
combination of the two fixed fibre sections.  This is the independence input
for the full-level-three basis. -/
theorem levelThreeCombination_ne_zero
    {K : Type*} [Field K] [DecidableEq K]
    (f : CoordinateRing →+* K) (a b : Fin 3)
    (hab : a ≠ 0 ∨ b ≠ 0) :
    a.val • firstLevelPointInFiber f + b.val • secondLevelPointInFiber f ≠ 0 :=
  finThree_nsmul_add_nsmul_ne_zero
    (firstLevelPointInFiber_ne_zero f)
    (secondLevelPointInFiber_ne_zero f)
    (firstLevelPointInFiber_three_nsmul f)
    (secondLevelPointInFiber_three_nsmul f)
    (firstLevelPointInFiber_ne_secondLevelPointInFiber f)
    (firstLevelPointInFiber_ne_neg_secondLevelPointInFiber f)
    a b hab

/-- Every nonzero `Fin 3` combination of the fixed fibre sections has exact
additive order three. -/
theorem levelThreeCombination_addOrderOf_eq_three
    {K : Type*} [Field K] [DecidableEq K]
    (f : CoordinateRing →+* K) (a b : Fin 3)
    (hab : a ≠ 0 ∨ b ≠ 0) :
    addOrderOf
      (a.val • firstLevelPointInFiber f + b.val • secondLevelPointInFiber f) = 3 :=
  addOrderOf_nsmul_add_nsmul_eq_three
    (firstLevelPointInFiber_three_nsmul f)
    (secondLevelPointInFiber_three_nsmul f)
    (levelThreeCombination_ne_zero f a b hab)

/-- Integer multiples of a point, as an additive homomorphism.  This is the
upstairs map used to descend a point killed by three to `ZMod 3`. -/
def integerPointHom {G : Type*} [AddCommGroup G] (P : G) : ℤ →+ G where
  toFun m := m • P
  map_zero' := zero_zsmul P
  map_add' m n := add_zsmul P m n

@[simp]
theorem integerPointHom_natCast
    {G : Type*} [AddCommGroup G] (P : G) (n : ℕ) :
    integerPointHom P (n : ℤ) = n • P := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.cast_succ, map_add, ih]
      simp [integerPointHom, succ_nsmul]

theorem integerPointHom_three_eq_zero
    {G : Type*} [AddCommGroup G] (P : G) (hP : 3 • P = 0) :
    integerPointHom P ((3 : ℕ) : ℤ) = 0 := by
  rw [integerPointHom_natCast]
  exact hP

/-- A point annihilated by three determines an additive homomorphism from
`ZMod 3`. -/
noncomputable def zmodThreePointHom
    {G : Type*} [AddCommGroup G] (P : G) (hP : 3 • P = 0) :
    ZMod 3 →+ G :=
  ZMod.lift 3 ⟨integerPointHom P, integerPointHom_three_eq_zero P hP⟩

@[simp]
theorem zmodThreePointHom_apply
    {G : Type*} [AddCommGroup G] (P : G) (hP : 3 • P = 0)
    (a : ZMod 3) :
    zmodThreePointHom P hP a = a.val • P := by
  unfold zmodThreePointHom
  have hlift :=
    ZMod.lift_coe 3
      ⟨integerPointHom P, integerPointHom_three_eq_zero P hP⟩
      (a.val : ℤ)
  change
    ZMod.lift 3
        ⟨integerPointHom P, integerPointHom_three_eq_zero P hP⟩ a =
      a.val • P
  calc
    _ = integerPointHom P (a.val : ℤ) := by
      simpa [integerPointHom] using! hlift
    _ = a.val • P := integerPointHom_natCast P a.val

/-- The two fixed sections determine the level-three coefficient
homomorphism in every field-valued fibre. -/
noncomputable def levelThreeCombinationHom
    {K : Type*} [Field K] [DecidableEq K]
    (f : CoordinateRing →+* K) :
    ZMod 3 × ZMod 3 →+ (universalCurve.map f).toAffine.Point where
  toFun ab :=
    ab.1.val • firstLevelPointInFiber f +
      ab.2.val • secondLevelPointInFiber f
  map_zero' := by simp
  map_add' x y := by
    have hfirst :=
      (zmodThreePointHom
        (firstLevelPointInFiber f)
        (firstLevelPointInFiber_three_nsmul f)).map_add x.1 y.1
    have hsecond :=
      (zmodThreePointHom
        (secondLevelPointInFiber f)
        (secondLevelPointInFiber_three_nsmul f)).map_add x.2 y.2
    simp only [zmodThreePointHom_apply] at hfirst hsecond
    change
      (x.1 + y.1).val • firstLevelPointInFiber f +
          (x.2 + y.2).val • secondLevelPointInFiber f =
        (x.1.val • firstLevelPointInFiber f +
            x.2.val • secondLevelPointInFiber f) +
          (y.1.val • firstLevelPointInFiber f +
            y.2.val • secondLevelPointInFiber f)
    rw [hfirst, hsecond]
    abel

@[simp]
theorem levelThreeCombinationHom_apply
    {K : Type*} [Field K] [DecidableEq K]
    (f : CoordinateRing →+* K) (ab : ZMod 3 × ZMod 3) :
    levelThreeCombinationHom f ab =
      ab.1.val • firstLevelPointInFiber f +
        ab.2.val • secondLevelPointInFiber f := rfl

/-- No nonzero coefficient pair is in the kernel of the fixed level-three
coefficient homomorphism. -/
theorem levelThreeCombinationHom_ne_zero
    {K : Type*} [Field K] [DecidableEq K]
    (f : CoordinateRing →+* K) (ab : ZMod 3 × ZMod 3)
    (hab : ab ≠ 0) :
    levelThreeCombinationHom f ab ≠ 0 := by
  apply levelThreeCombination_ne_zero f ab.1 ab.2
  by_contra hcoeff
  have hzero : ab.1 = 0 ∧ ab.2 = 0 := by
    simpa only [not_or, not_ne_iff] using! hcoeff
  exact hab (Prod.ext hzero.1 hzero.2)

/-- The two fixed fibre sections are independent over `ZMod 3`. -/
theorem levelThreeCombinationHom_injective
    {K : Type*} [Field K] [DecidableEq K]
    (f : CoordinateRing →+* K) :
    Function.Injective (levelThreeCombinationHom f) := by
  intro x y hxy
  have hzero : levelThreeCombinationHom f (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hsub : x - y = 0 := by
    by_contra hne
    exact levelThreeCombinationHom_ne_zero f (x - y) hne hzero
  exact sub_eq_zero.mp hsub

/-- The coefficient homomorphism has trivial kernel in every field-valued
fibre. -/
theorem levelThreeCombinationHom_ker_eq_bot
    {K : Type*} [Field K] [DecidableEq K]
    (f : CoordinateRing →+* K) :
    (levelThreeCombinationHom f).ker = ⊥ := by
  rw [AddMonoidHom.ker_eq_bot_iff]
  exact levelThreeCombinationHom_injective f

/-- The Weierstrass equation, regarded as a monic quadratic in the
`y`-coordinate over a fixed `x`-coordinate. -/
noncomputable def fiberYPolynomial
    {K : Type*} [Field K] (W : WeierstrassCurve K) (x : K) : Polynomial K :=
  Polynomial.monomial 2 1 +
    Polynomial.monomial 1 (W.a₁ * x + W.a₃) -
    Polynomial.monomial 0
      (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)

/-- The fibre equation is a genuine quadratic in `y`; in particular it is
not the zero polynomial over any field. -/
theorem fiberYPolynomial_ne_zero
    {K : Type*} [Field K] (W : WeierstrassCurve K) (x : K) :
    fiberYPolynomial W x ≠ 0 := by
  have hcoeff : (fiberYPolynomial W x).coeff 2 = 1 := by
    simp only [fiberYPolynomial, Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_monomial]
    norm_num
  intro hzero
  have hcoeffZero := congrArg (fun p : Polynomial K => p.coeff 2) hzero
  have : (1 : K) = 0 := by
    simpa only [hcoeff, Polynomial.coeff_zero] using! hcoeffZero
  exact one_ne_zero this

/-- The fibre equation has polynomial degree at most two in `y`. -/
theorem fiberYPolynomial_natDegree_le_two
    {K : Type*} [Field K] (W : WeierstrassCurve K) (x : K) :
    (fiberYPolynomial W x).natDegree ≤ 2 := by
  have hmono (n : ℕ) (a : K) :
      (Polynomial.monomial n a).natDegree ≤ n :=
    Polynomial.natDegree_monomial_le a
  simp only [fiberYPolynomial]
  calc
    (Polynomial.monomial 2 1 +
        Polynomial.monomial 1 (W.a₁ * x + W.a₃) -
        Polynomial.monomial 0
          (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)).natDegree ≤
        max
          (Polynomial.monomial 2 1 +
            Polynomial.monomial 1 (W.a₁ * x + W.a₃)).natDegree
          (Polynomial.monomial 0
            (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)).natDegree :=
      Polynomial.natDegree_sub_le _ _
    _ ≤ 2 := by
      apply max_le
      · calc
          (Polynomial.monomial 2 1 +
              Polynomial.monomial 1 (W.a₁ * x + W.a₃)).natDegree ≤
              max (Polynomial.monomial 2 (1 : K)).natDegree
                (Polynomial.monomial 1
                  (W.a₁ * x + W.a₃)).natDegree :=
            Polynomial.natDegree_add_le _ _
          _ ≤ 2 := by
            apply max_le
            · exact hmono 2 1
            · exact (hmono 1 (W.a₁ * x + W.a₃)).trans (by norm_num)
      · exact (hmono 0
          (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)).trans (by norm_num)

/-- For each fixed `x`, at most two `y`-coordinates satisfy the fibre
equation.  This is the two-point fibre bound used in the nine-point estimate
for full three-torsion. -/
theorem fiberYPolynomial_roots_card_le_two
    {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) (x : K) :
    (fiberYPolynomial W x).roots.toFinset.card ≤ 2 := by
  calc
    (fiberYPolynomial W x).roots.toFinset.card ≤
        (fiberYPolynomial W x).roots.card := Multiset.toFinset_card_le _
    _ ≤ (fiberYPolynomial W x).natDegree :=
      Polynomial.card_roots' _
    _ ≤ 2 := fiberYPolynomial_natDegree_le_two W x

/-- The third division polynomial of any generalized Weierstrass curve has
natural degree at most four.  This is the polynomial half of the four possible
`x`-coordinates in the fibrewise three-torsion count. -/
theorem psiThree_natDegree_le_four
    {K : Type*} [Field K] (W : WeierstrassCurve K) :
    W.Ψ₃.natDegree ≤ 4 := by
  rw [WeierstrassCurve.Ψ₃]
  compute_degree

/-- At every field-valued point of the fixed rational fine-level base, the
specialized third division polynomial is nonzero.  Its leading coefficient is
`3`, which stays a unit because the specialization contains the rational base
map. -/
theorem universalCurve_map_psiThree_ne_zero
    {K : Type*} [Field K] (f : CoordinateRing →+* K) :
    (universalCurve.map f).Ψ₃ ≠ 0 := by
  have hunitQ : IsUnit (3 : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)
  have hunitK : IsUnit (3 : K) := by
    simpa using! hunitQ.map (f.comp (algebraMap ℚ CoordinateRing))
  have hthree : (3 : K) ≠ 0 := hunitK.ne_zero
  have hCthree : (Polynomial.C (3 : K) : Polynomial K) ≠ 0 := by
    intro h
    apply hthree
    apply Polynomial.C_injective
    simpa using! h
  have hdegree : (universalCurve.map f).Ψ₃.natDegree = 4 := by
    rw [WeierstrassCurve.Ψ₃]
    compute_degree
    · simpa using! hCthree
    all_goals norm_num
  intro hzero
  rw [hzero] at hdegree
  norm_num at hdegree

/-- The specialized third division polynomial has at most four distinct roots,
so at most four `x`-coordinates can occur among nonzero fibrewise
three-torsion points. -/
theorem universalCurve_map_psiThree_roots_card_le_four
    {K : Type*} [Field K] [DecidableEq K]
    (f : CoordinateRing →+* K) :
    (universalCurve.map f).Ψ₃.roots.toFinset.card ≤ 4 := by
  calc
    (universalCurve.map f).Ψ₃.roots.toFinset.card ≤
        (universalCurve.map f).Ψ₃.roots.card := Multiset.toFinset_card_le _
    _ ≤ (universalCurve.map f).Ψ₃.natDegree := Polynomial.card_roots' _
    _ ≤ 4 := psiThree_natDegree_le_four _

/-- The `y`-coordinate of every nonsingular affine point belongs to the
quadratic root set over its fixed `x`-coordinate. -/
theorem y_mem_fiberYPolynomial_roots
    {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] {x y : K}
    (hxy : W.toAffine.Nonsingular x y) :
    y ∈ (fiberYPolynomial W x).roots.toFinset := by
  have heq : W.toAffine.Equation x y :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mpr hxy
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  have heval : (fiberYPolynomial W x).eval y = 0 := by
    simp only [fiberYPolynomial, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_monomial, pow_zero, pow_one, mul_one]
    rw [sub_eq_zero]
    calc
      1 * y ^ 2 + (W.a₁ * x + W.a₃) * y =
          y ^ 2 + W.a₁ * x * y + W.a₃ * y := by ring
      _ = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := heq
  simpa only [Multiset.mem_toFinset] using!
    (Polynomial.mem_roots (fiberYPolynomial_ne_zero W x)).2 heval

/-- The actual subgroup of points annihilated by three in a field-valued
fibre of the fixed universal elliptic curve. -/
noncomputable abbrev threeTorsionInFiber
    {K : Type*} [Field K] [DecidableEq K]
    (f : CoordinateRing →+* K) :
    AddSubgroup (universalCurve.map f).toAffine.Point :=
  AddSubgroup.torsionBy (universalCurve.map f).toAffine.Point (3 : ℤ)

/-- A point in the actual fibrewise three-torsion subgroup has its double
equal to its inverse.  This is the group-theoretic reduction used to recover
the vanishing of the third division polynomial from the point equation. -/
theorem two_nsmul_eq_neg_of_mem_threeTorsion
    {K : Type*} [Field K] [DecidableEq K]
    (f : CoordinateRing →+* K) (P : threeTorsionInFiber f) :
    2 • (P : (universalCurve.map f).toAffine.Point) = -P := by
  have hthree : 3 • (P : (universalCurve.map f).toAffine.Point) = 0 :=
    (AddSubgroup.torsionBy.nsmul_iff
      (A := (universalCurve.map f).toAffine.Point) (n := 3)).1 P.property
  rw [eq_neg_iff_add_eq_zero]
  calc
    2 • (P : (universalCurve.map f).toAffine.Point) + P =
        (2 + 1) • (P : (universalCurve.map f).toAffine.Point) := by
          rw [add_nsmul, one_nsmul]
    _ = 3 • (P : (universalCurve.map f).toAffine.Point) := by norm_num
    _ = 0 := hthree

/-- The fixed pair of level sections defines a homomorphism into the actual
three-torsion subgroup in every field-valued fibre. -/
noncomputable def levelThreeTorsionHom
    {K : Type*} [Field K] [DecidableEq K]
    (f : CoordinateRing →+* K) :
    ZMod 3 × ZMod 3 →+ threeTorsionInFiber f where
  toFun ab := ⟨levelThreeCombinationHom f ab, by
    change levelThreeCombinationHom f ab ∈
      AddSubgroup.torsionBy (universalCurve.map f).toAffine.Point (3 : ℤ)
    have hthree : 3 • levelThreeCombinationHom f ab = 0 := by
      calc
        3 • levelThreeCombinationHom f ab =
            levelThreeCombinationHom f (3 • ab) :=
          ((levelThreeCombinationHom f).map_nsmul 3 ab).symm
        _ = levelThreeCombinationHom f 0 := by
          rw [show 3 • ab = 0 by
            rw [← Nat.cast_smul_eq_nsmul (ZMod 3) 3 ab]
            simp only [ZMod.natCast_self, zero_smul]]
        _ = 0 := map_zero (levelThreeCombinationHom f)
    exact (AddSubgroup.torsionBy.nsmul_iff
      (A := (universalCurve.map f).toAffine.Point) (n := 3)).2 hthree
    ⟩
  map_zero' := by
    apply Subtype.ext
    exact map_zero (levelThreeCombinationHom f)
  map_add' x y := by
    apply Subtype.ext
    exact map_add (levelThreeCombinationHom f) x y

@[simp]
theorem levelThreeTorsionHom_apply
    {K : Type*} [Field K] [DecidableEq K]
    (f : CoordinateRing →+* K) (ab : ZMod 3 × ZMod 3) :
    (levelThreeTorsionHom f ab :
      (universalCurve.map f).toAffine.Point) =
        levelThreeCombinationHom f ab := rfl

/-- The fixed full-level-three pair embeds `(ZMod 3) × (ZMod 3)` into the
actual three-torsion subgroup in every field-valued fibre. -/
theorem levelThreeTorsionHom_injective
    {K : Type*} [Field K] [DecidableEq K]
    (f : CoordinateRing →+* K) :
    Function.Injective (levelThreeTorsionHom f) := by
  intro x y hxy
  apply levelThreeCombinationHom_injective f
  exact congrArg Subtype.val hxy

/-- Encode the identity separately and a nonzero fibrewise three-torsion
point by its actual `x`- and `y`-coordinates.  The coordinates land in the
specialized third-division-polynomial root set and the corresponding
quadratic fibre root set. -/
noncomputable def threeTorsionCoordinateCode
    {K : Type*} [Field K] [DecidableEq K]
    (f : CoordinateRing →+* K) :
    threeTorsionInFiber f →
      Unit ⊕
        Σ x : (universalCurve.map f).Ψ₃.roots.toFinset,
          (fiberYPolynomial (universalCurve.map f) x.1).roots.toFinset := by
  letI : (universalCurve.map f).IsElliptic :=
    universalCurve_map_isElliptic f
  intro P
  rcases P with ⟨P, hP⟩
  have hthree : 3 • P = 0 :=
    (AddSubgroup.torsionBy.nsmul_iff
      (A := (universalCurve.map f).toAffine.Point) (n := 3)).1 hP
  cases P with
  | zero => exact Sum.inl ()
  | @some x y hxy =>
      exact Sum.inr ⟨⟨x, by
        apply Multiset.mem_toFinset.mpr
        exact (Polynomial.mem_roots
          (universalCurve_map_psiThree_ne_zero f)).2
            (psiThree_eval_eq_zero_of_three_nsmul_some_eq_zero
              (universalCurve.map f) hxy hthree)⟩,
        ⟨y, y_mem_fiberYPolynomial_roots
          (universalCurve.map f) hxy⟩⟩

/-- The coordinate encoding loses no information: affine curve points are
determined by their two displayed coordinates, while the identity occupies
the disjoint summand. -/
theorem threeTorsionCoordinateCode_injective
    {K : Type*} [Field K] [DecidableEq K]
    (f : CoordinateRing →+* K) :
    Function.Injective (threeTorsionCoordinateCode f) := by
  intro P Q hPQ
  apply Subtype.ext
  rcases P with ⟨P, hP⟩
  rcases Q with ⟨Q, hQ⟩
  cases P with
  | zero =>
      cases Q with
      | zero => rfl
      | some _ _ hxy => simp [threeTorsionCoordinateCode] at hPQ
  | some _ _ hPxy =>
      cases Q with
      | zero => simp [threeTorsionCoordinateCode] at hPQ
      | some _ _ hQxy =>
          simp only [threeTorsionCoordinateCode, Sum.inr.injEq,
            Sigma.ext_iff, Subtype.ext_iff] at hPQ
          obtain ⟨rfl, hy⟩ := hPQ
          cases hy
          rfl

/-- Every field-valued fibre of the fixed universal elliptic curve has at
most nine points annihilated by three: one identity and at most two points
above each of the at most four roots of the specialized `Ψ₃`. -/
theorem threeTorsionInFiber_natCard_le_nine
    {K : Type*} [Field K] [DecidableEq K]
    (f : CoordinateRing →+* K) :
    Nat.card (threeTorsionInFiber f) ≤ 9 := by
  let X := (universalCurve.map f).Ψ₃.roots.toFinset
  let Y : X → Finset K := fun x =>
    (fiberYPolynomial (universalCurve.map f) x.1).roots.toFinset
  calc
    Nat.card (threeTorsionInFiber f) ≤
        Nat.card (Unit ⊕ Σ x : X, Y x) :=
      Nat.card_le_card_of_injective (threeTorsionCoordinateCode f)
        (threeTorsionCoordinateCode_injective f)
    _ = 1 + ∑ x : X, (Y x).card := by
      simp [Nat.card_eq_fintype_card]
    _ ≤ 1 + ∑ _x : X, 2 := by
      gcongr with x
      exact fiberYPolynomial_roots_card_le_two
        (universalCurve.map f) x.1
    _ = 1 + X.card * 2 := by simp
    _ ≤ 1 + 4 * 2 := by
      gcongr
      exact universalCurve_map_psiThree_roots_card_le_four f
    _ = 9 := by norm_num

/-- The two fixed level-three sections span every point annihilated by three
in every field-valued fibre.  The already-proved injectivity supplies nine
distinct points, while `threeTorsionInFiber_natCard_le_nine` rules out any
additional point. -/
theorem levelThreeTorsionHom_surjective
    {K : Type*} [Field K] [DecidableEq K]
    (f : CoordinateRing →+* K) :
    Function.Surjective (levelThreeTorsionHom f) := by
  letI : Finite (threeTorsionInFiber f) :=
    Finite.of_injective (threeTorsionCoordinateCode f)
      (threeTorsionCoordinateCode_injective f)
  letI : Fintype (threeTorsionInFiber f) := Fintype.ofFinite _
  have hsource : Nat.card (ZMod 3 × ZMod 3) = 9 := by norm_num
  have hlower : 9 ≤ Nat.card (threeTorsionInFiber f) := by
    rw [← hsource]
    exact Nat.card_le_card_of_injective (levelThreeTorsionHom f)
      (levelThreeTorsionHom_injective f)
  have htarget : Nat.card (threeTorsionInFiber f) = 9 :=
    Nat.le_antisymm (threeTorsionInFiber_natCard_le_nine f) hlower
  have hcard : Nat.card (ZMod 3 × ZMod 3) =
      Nat.card (threeTorsionInFiber f) := hsource.trans htarget.symm
  have hbijective : Function.Bijective (levelThreeTorsionHom f) :=
    (Fintype.bijective_iff_injective_and_card
      (levelThreeTorsionHom f)).mpr
      ⟨levelThreeTorsionHom_injective f, by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
        exact hcard⟩
  exact hbijective.surjective

end StandardModularFineLevelThreeScheme
end VasiuICM
