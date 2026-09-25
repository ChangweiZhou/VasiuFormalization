import RequestProject.Vasiu.StandardModularLevelNineFibre
import RequestProject.Vasiu.StandardModularFineLevelThreeTorsion
import RequestProject.Vasiu.EllipticCurveThreeTorsionBound

/-!
# Level nine over level three: the level structure in the fibres

Iteration 2, track B (`docs/ITERATION_02_LOG.md`).  Over any field `F` carrying level-three
parameters (`FieldParams`):

* `levelThree_indep`: `T`, `Q₀` are independent points of order three;
* `threeTorsion_eq`: they exhaust the three-torsion (with the repository's genuine bound
  `#E[3] ≤ 9`);
* `levelNine_indep`, `PRoots.nine_nsmul`: for any cube roots, `P` and `Q` are independent
  points of order nine with `3P = T`, `3Q = Q₀` — a full level-nine structure lifting the
  level-three one (`(ℤ/9)² ↪ E[9]`);
* `PRoots.point_injective`, `QRoots.point_injective`: distinct cube roots give distinct points;
* `PRoots.exists_of_three_nsmul`, `QRoots.exists_of_three_nsmul`: over an algebraically closed
  field every `P` with `3P = T` (resp. `Q` with `3Q = Q₀`) comes from cube roots.

Together: over an algebraically closed field, the cube-root data over a level-three point are in
bijection with the level-nine structures `(P, Q)` lifting it (`levelNineLifts_bijective`).
-/

set_option linter.unusedSectionVars false

namespace VasiuICM
namespace StandardModularLevelNine

open WeierstrassCurve WeierstrassCurve.Affine

namespace FieldParams

variable {F : Type*} [Field F] [DecidableEq F] (p : FieldParams F)

theorem T_ne_zero : p.T ≠ 0 := Point.some_ne_zero _
theorem Q0_ne_zero : p.Q0 ≠ 0 := Point.some_ne_zero _

theorem T_addOrderOf : addOrderOf p.T = 3 := addOrderOf_eq_prime p.T_three p.T_ne_zero
theorem Q0_addOrderOf : addOrderOf p.Q0 = 3 := addOrderOf_eq_prime p.Q0_three p.Q0_ne_zero

theorem Q0_not_mem : p.Q0 ∉ AddSubgroup.zmultiples p.T := by
  intro h
  have h3 : (3 : ℤ) • p.T = 0 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by norm_num, natCast_zsmul, p.T_three]
  rcases eq_zero_or_eq_or_eq_neg_of_mem_zmultiples h3 h with h | h | h
  · exact p.Q0_ne_zero h
  · exact p.Q0_ne_T h
  · exact p.Q0_ne_neg_T h

/-- **The level-three structure in the fibre**: `T`, `Q₀` are independent of order three. -/
theorem levelThree_indep (m n : ℤ) (h : m • p.T + n • p.Q0 = 0) : (3 : ℤ) ∣ m ∧ (3 : ℤ) ∣ n :=
  dvd_three_of_zsmul_add_zsmul_eq_zero p.T_addOrderOf p.Q0_addOrderOf p.Q0_not_mem m n h

theorem fin_indep (i j : ℕ) (hi : i < 3) (hj : j < 3) (h : i • p.T + j • p.Q0 = 0) :
    i = 0 ∧ j = 0 := by
  have h' : (i : ℤ) • p.T + (j : ℤ) • p.Q0 = 0 := by simpa [natCast_zsmul] using h
  obtain ⟨hi', hj'⟩ := p.levelThree_indep _ _ h'
  omega

/-- **`T`, `Q₀` exhaust the three-torsion.** -/
theorem threeTorsion_eq (R : p.curve.toAffine.Point) (hR : (3 : ℕ) • R = 0) :
    ∃ i j : ℕ, i < 3 ∧ j < 3 ∧ R = i • p.T + j • p.Q0 := by
  let g : Fin 3 × Fin 3 → p.curve.toAffine.Point := fun ij => ij.1.val • p.T + ij.2.val • p.Q0
  have hg : Function.Injective g := by
    intro a b hab
    have hz : ((a.1.val : ℤ) - b.1.val) • p.T + ((a.2.val : ℤ) - b.2.val) • p.Q0 = 0 := by
      have : (a.1.val : ℤ) • p.T + (a.2.val : ℤ) • p.Q0 =
          (b.1.val : ℤ) • p.T + (b.2.val : ℤ) • p.Q0 := by
        simpa [g, natCast_zsmul] using hab
      rw [sub_zsmul, sub_zsmul]
      rw [← sub_eq_zero] at this
      rw [← this]; abel
    obtain ⟨h1, h2⟩ := p.levelThree_indep _ _ hz
    have := a.1.isLt; have := a.2.isLt; have := b.1.isLt; have := b.2.isLt
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  let S : Set p.curve.toAffine.Point := {P | (3 : ℕ) • P = 0}
  have hsub : Set.range g ⊆ S := by
    rintro _ ⟨ij, rfl⟩
    simp only [S, Set.mem_setOf_eq, g, smul_add, smul_smul]
    rw [mul_comm, ← smul_smul, p.T_three, mul_comm, ← smul_smul, p.Q0_three]
    simp
  have hfin := EllipticCurveThreeTorsion.threeTorsion_finite p.curve.toAffine p.h3
  have hle := EllipticCurveThreeTorsion.threeTorsion_ncard_le_nine p.curve.toAffine p.h3
  have hrange : (Set.range g).ncard = 9 := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hg, Set.ncard_univ]
    simp
  have heq : Set.range g = S :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [hrange]; exact hle) hfin
  have hmem : R ∈ Set.range g := by rw [heq]; exact hR
  obtain ⟨⟨i, j⟩, hij⟩ := hmem
  exact ⟨i.val, j.val, i.isLt, j.isLt, hij.symm⟩

theorem cube_root_of_unity {t : F} (ht : t ^ 3 = 1) : t = 1 ∨ t = p.w ∨ t = p.w ^ 2 := by
  have h : (t - 1) * ((t - p.w) * (t - p.w ^ 2)) = 0 := by
    linear_combination ht + (-t ^ 2 + p.w * t - (p.w - 1)) * p.hw
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inr (Or.inl (sub_eq_zero.mp h))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h))

theorem pow_eq_of_cube_eq {x y : F} (hx : x ≠ 0) (h : y ^ 3 = x ^ 3) :
    ∃ a : ℕ, a < 3 ∧ y = p.w ^ a * x := by
  have ht : (y / x) ^ 3 = 1 := by rw [div_pow, h, div_self (pow_ne_zero _ hx)]
  rcases p.cube_root_of_unity ht with h | h | h
  · exact ⟨0, by norm_num, by rw [pow_zero, one_mul]; field_simp at h; exact h⟩
  · exact ⟨1, by norm_num, by rw [pow_one]; field_simp at h; rw [h]; ring⟩
  · exact ⟨2, by norm_num, by field_simp at h; rw [h]; ring⟩


theorem kuP_ne_zero : kuP.eval p.w p.c ≠ 0 := by
  simp only [kuP, KummerNormalForm.ZW.eval_mul _ p.hw, KummerNormalForm.ZW.eval_add, zW_eval,
    zc_eval, zpow_eval, zC_eval]
  push_cast
  exact mul_ne_zero (by simpa [sub_eq_add_neg] using p.w_sub_one_ne_zero) (pow_ne_zero _ p.hc)

theorem kvP_ne_zero : kvP.eval p.w p.c ≠ 0 := by
  simp only [kvP, KummerNormalForm.ZW.eval_mul _ p.hw, zW_eval, zc_eval, zpow_eval, zC_eval,
    zE_eval]
  have h9 : ((-9 : ℤ) : F) ≠ 0 := by
    push_cast; rw [neg_ne_zero, show (9 : F) = 3 * 3 by norm_num]; exact mul_ne_zero p.h3 p.h3
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h9 p.w_ne_zero) (pow_ne_zero _ p.hc))
    (pow_ne_zero _ p.he)

theorem kuQ_ne_zero : kuQ.eval p.w p.c ≠ 0 := by
  simp only [kuQ, KummerNormalForm.ZW.eval_mul _ p.hw, KummerNormalForm.ZW.eval_add, zW_eval,
    zc_eval, zC_eval, zF_eval]
  have h9 : ((9 : ℤ) : F) ≠ 0 := by
    push_cast; rw [show (9 : F) = 3 * 3 by norm_num]; exact mul_ne_zero p.h3 p.h3
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h9 (by simpa using p.w_add_two_ne_zero)) p.hc) p.hf

theorem kvQ_ne_zero : kvQ.eval p.w p.c ≠ 0 := by
  simp only [kvQ, KummerNormalForm.ZW.eval_mul _ p.hw, KummerNormalForm.ZW.eval_add, zW_eval,
    zc_eval, zC_eval]
  have h9 : ((9 : ℤ) : F) ≠ 0 := by
    push_cast; rw [show (9 : F) = 3 * 3 by norm_num]; exact mul_ne_zero p.h3 p.h3
  exact mul_ne_zero (mul_ne_zero h9 (by simpa [sub_eq_add_neg] using p.w_sub_one_ne_zero)) p.hc

namespace PRoots

variable {p}

@[ext] theorem ext {r r' : p.PRoots} (hu : r.u = r'.u) (hv : r.v = r'.v) : r = r' := by
  cases r; cases r'; simp only at hu hv; subst hu; subst hv; rfl

theorem point_congr {r r' : p.PRoots} (hu : r.u = r'.u) (hv : r.v = r'.v) :
    r.point = r'.point := by rw [ext hu hv]

theorem nine_nsmul (r : p.PRoots) : (9 : ℕ) • r.point = 0 := by
  rw [show (9 : ℕ) = 3 * 3 by norm_num, mul_nsmul, r.three_nsmul, p.T_three]

theorem shift (r : p.PRoots) (a b : ℕ) :
    ∃ r' : p.PRoots, r'.u = p.w ^ a * r.u ∧ r'.v = p.w ^ b * r.v ∧
      r'.point = r.point + a • p.T + b • p.Q0 := by
  induction a with
  | zero =>
    induction b with
    | zero => exact ⟨r, by simp, by simp, by simp⟩
    | succ b ih =>
      obtain ⟨r', hu, hv, hp⟩ := ih
      refine ⟨r'.mulV, by simp [mulV, hu], by simp [mulV, hv, pow_succ]; ring, ?_⟩
      rw [point_mulV, hp, succ_nsmul]; abel
  | succ a ih =>
    obtain ⟨r', hu, hv, hp⟩ := ih
    refine ⟨r'.mulU, by simp [mulU, hu, pow_succ]; ring, by simp [mulU, hv], ?_⟩
    rw [point_mulU, hp, succ_nsmul]; abel

theorem u_ne_zero (r : p.PRoots) : r.u ≠ 0 := by
  intro h
  have := r.hu
  rw [h, zero_pow (by norm_num)] at this
  exact p.kuP_ne_zero this.symm

theorem v_ne_zero (r : p.PRoots) : r.v ≠ 0 := by
  intro h
  have := r.hv
  rw [h, zero_pow (by norm_num)] at this
  exact p.kvP_ne_zero this.symm

/-- **Distinct cube roots give distinct points.** -/
theorem point_injective {r r' : p.PRoots} (h : r.point = r'.point) : r = r' := by
  obtain ⟨a, ha, hua⟩ := p.pow_eq_of_cube_eq r.u_ne_zero (by rw [r'.hu, r.hu])
  obtain ⟨b, hb, hvb⟩ := p.pow_eq_of_cube_eq r.v_ne_zero (by rw [r'.hv, r.hv])
  obtain ⟨r'', hu'', hv'', hp''⟩ := r.shift a b
  have hr' : r' = r'' := ext (by rw [hua, hu'']) (by rw [hvb, hv''])
  rw [hr', hp''] at h
  have h0 : a • p.T + b • p.Q0 = 0 := by
    have := congrArg (· - r.point) h
    simp only [sub_self] at this
    rw [this]; abel
  obtain ⟨rfl, rfl⟩ := p.fin_indep a b ha hb h0
  exact ext (by simpa using hua.symm) (by simpa using hvb.symm)

/-- **Over an algebraically closed field every `3P = T` comes from cube roots.** -/
theorem exists_of_three_nsmul [IsAlgClosed F] (P : p.curve.toAffine.Point)
    (hP : (3 : ℕ) • P = p.T) : ∃ r : p.PRoots, r.point = P := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (kuP.eval p.w p.c) (by norm_num : 0 < 3)
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (kvP.eval p.w p.c) (by norm_num : 0 < 3)
  let r0 : p.PRoots := ⟨u, v, hu, hv⟩
  have hR : (3 : ℕ) • (P - r0.point) = 0 := by
    rw [smul_sub, hP, r0.three_nsmul, sub_self]
  obtain ⟨i, j, -, -, hij⟩ := p.threeTorsion_eq _ hR
  obtain ⟨r', -, -, hp'⟩ := r0.shift i j
  refine ⟨r', ?_⟩
  rw [hp', add_assoc, ← hij]; abel

end PRoots

namespace QRoots

variable {p}

@[ext] theorem ext {r r' : p.QRoots} (hu : r.u = r'.u) (hv : r.v = r'.v) : r = r' := by
  cases r; cases r'; simp only at hu hv; subst hu; subst hv; rfl

theorem point_congr {r r' : p.QRoots} (hu : r.u = r'.u) (hv : r.v = r'.v) :
    r.point = r'.point := by rw [ext hu hv]

theorem nine_nsmul (r : p.QRoots) : (9 : ℕ) • r.point = 0 := by
  rw [show (9 : ℕ) = 3 * 3 by norm_num, mul_nsmul, r.three_nsmul, p.Q0_three]

theorem shift (r : p.QRoots) (a b : ℕ) :
    ∃ r' : p.QRoots, r'.u = p.w ^ a * r.u ∧ r'.v = p.w ^ b * r.v ∧
      r'.point = r.point + a • p.T + b • p.Q0 := by
  induction a with
  | zero =>
    induction b with
    | zero => exact ⟨r, by simp, by simp, by simp⟩
    | succ b ih =>
      obtain ⟨r', hu, hv, hp⟩ := ih
      refine ⟨r'.mulV, by simp [mulV, hu], by simp [mulV, hv, pow_succ]; ring, ?_⟩
      rw [point_mulV, hp, succ_nsmul]; abel
  | succ a ih =>
    obtain ⟨r', hu, hv, hp⟩ := ih
    refine ⟨r'.mulU, by simp [mulU, hu, pow_succ]; ring, by simp [mulU, hv], ?_⟩
    rw [point_mulU, hp, succ_nsmul]; abel

theorem u_ne_zero (r : p.QRoots) : r.u ≠ 0 := by
  intro h
  have := r.hu
  rw [h, zero_pow (by norm_num)] at this
  exact p.kuQ_ne_zero this.symm

theorem v_ne_zero (r : p.QRoots) : r.v ≠ 0 := by
  intro h
  have := r.hv
  rw [h, zero_pow (by norm_num)] at this
  exact p.kvQ_ne_zero this.symm

/-- **Distinct cube roots give distinct points.** -/
theorem point_injective {r r' : p.QRoots} (h : r.point = r'.point) : r = r' := by
  obtain ⟨a, ha, hua⟩ := p.pow_eq_of_cube_eq r.u_ne_zero (by rw [r'.hu, r.hu])
  obtain ⟨b, hb, hvb⟩ := p.pow_eq_of_cube_eq r.v_ne_zero (by rw [r'.hv, r.hv])
  obtain ⟨r'', hu'', hv'', hp''⟩ := r.shift a b
  have hr' : r' = r'' := ext (by rw [hua, hu'']) (by rw [hvb, hv''])
  rw [hr', hp''] at h
  have h0 : a • p.T + b • p.Q0 = 0 := by
    have := congrArg (· - r.point) h
    simp only [sub_self] at this
    rw [this]; abel
  obtain ⟨rfl, rfl⟩ := p.fin_indep a b ha hb h0
  exact ext (by simpa using hua.symm) (by simpa using hvb.symm)

/-- **Over an algebraically closed field every `3P = Q0` comes from cube roots.** -/
theorem exists_of_three_nsmul [IsAlgClosed F] (P : p.curve.toAffine.Point)
    (hP : (3 : ℕ) • P = p.Q0) : ∃ r : p.QRoots, r.point = P := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (kuQ.eval p.w p.c) (by norm_num : 0 < 3)
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (kvQ.eval p.w p.c) (by norm_num : 0 < 3)
  let r0 : p.QRoots := ⟨u, v, hu, hv⟩
  have hR : (3 : ℕ) • (P - r0.point) = 0 := by
    rw [smul_sub, hP, r0.three_nsmul, sub_self]
  obtain ⟨i, j, -, -, hij⟩ := p.threeTorsion_eq _ hR
  obtain ⟨r', -, -, hp'⟩ := r0.shift i j
  refine ⟨r', ?_⟩
  rw [hp', add_assoc, ← hij]; abel

end QRoots

/-- **Full level-nine structure.**  For any cube-root data, `P` and `Q` are independent points
of order nine lifting `T` and `Q₀`: `m P + n Q = 0` forces `9 ∣ m` and `9 ∣ n`. -/
theorem levelNine_indep (r : p.PRoots) (s : p.QRoots) (m n : ℤ)
    (h : m • r.point + n • s.point = 0) : (9 : ℤ) ∣ m ∧ (9 : ℤ) ∣ n := by
  have hT : (3 : ℤ) • r.point = p.T := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by norm_num, natCast_zsmul, r.three_nsmul]
  have hQ : (3 : ℤ) • s.point = p.Q0 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by norm_num, natCast_zsmul, s.three_nsmul]
  have h3 : m • p.T + n • p.Q0 = 0 := by
    rw [← hT, ← hQ, smul_comm m, smul_comm n, ← smul_add, h, smul_zero]
  obtain ⟨⟨m', rfl⟩, ⟨n', rfl⟩⟩ := p.levelThree_indep m n h3
  have h' : m' • p.T + n' • p.Q0 = 0 := by
    rw [← hT, ← hQ, smul_smul, smul_smul, mul_comm m', mul_comm n']; exact h
  obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := p.levelThree_indep m' n' h'
  exact ⟨⟨a, by ring⟩, ⟨b, by ring⟩⟩

/-- **The fibre of `Y(9) → Y(3)` over an algebraically closed point.**  Cube-root data
`(u, v, u', v')` correspond bijectively to level-nine lifts `(P, Q)` with `3P = T`,
`3Q = Q₀`. -/
theorem levelNineLifts_bijective [IsAlgClosed F] :
    Function.Bijective (fun rs : p.PRoots × p.QRoots =>
      (⟨(rs.1.point, rs.2.point), rs.1.three_nsmul, rs.2.three_nsmul⟩ :
        {PQ : p.curve.toAffine.Point × p.curve.toAffine.Point //
          (3 : ℕ) • PQ.1 = p.T ∧ (3 : ℕ) • PQ.2 = p.Q0})) := by
  constructor
  · rintro ⟨r, s⟩ ⟨r', s'⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    exact Prod.ext (PRoots.point_injective h.1) (QRoots.point_injective h.2)
  · rintro ⟨⟨P, Q⟩, hP, hQ⟩
    obtain ⟨r, rfl⟩ := PRoots.exists_of_three_nsmul P hP
    obtain ⟨s, rfl⟩ := QRoots.exists_of_three_nsmul Q hQ
    exact ⟨(r, s), rfl⟩

end FieldParams

end StandardModularLevelNine
end VasiuICM

/-! ## Soundness check -/

#print axioms VasiuICM.StandardModularLevelNine.FieldParams.levelNine_indep
#print axioms VasiuICM.StandardModularLevelNine.FieldParams.levelNineLifts_bijective
