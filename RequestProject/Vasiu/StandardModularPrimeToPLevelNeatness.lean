import RequestProject.Vasiu.StandardModularPrimeToPLevelTorsion

/-!
# All-conjugates torsion-freeness of the prime-to-p modular level

This module proves that the production level H_p K^p(3) contains no
nontrivial rational torsion element in any finite-adelic conjugate. The proof
uses conjugation-invariance of trace and determinant, finite-order trace
bounds in rational GL2, and the level-three congruences modulo 3 and 9 away
from p.
-/

namespace VasiuICM
namespace PrimeToPLevelNeatness

open scoped BigOperators
open GeneralLinearCoordinate

abbrev RatGL2 := Matrix.GeneralLinearGroup (Fin 2) ℚ

theorem square_eq_trace_smul_sub_det_smul
    (A : Matrix (Fin 2) (Fin 2) ℚ) :
    A ^ 2 = A.trace • A - A.det • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  ext i j
  change (A ^ 2) i j = A.trace * A i j - A.det *
    (1 : Matrix (Fin 2) (Fin 2) ℚ) i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace_fin_two, Matrix.det_fin_two,
      Fin.sum_univ_two, pow_two] <;> ring

theorem pow_succ_succ_of_det_eq_one
    (A : Matrix (Fin 2) (Fin 2) ℚ) (hdet : A.det = 1) (n : ℕ) :
    A ^ (n + 2) = A.trace • A ^ (n + 1) - A ^ n := by
  calc
    A ^ (n + 2) = A ^ n * A ^ 2 := by rw [pow_add]
    _ = A ^ n * (A.trace • A - A.det •
        (1 : Matrix (Fin 2) (Fin 2) ℚ)) := by
      rw [square_eq_trace_smul_sub_det_smul]
    _ = A.trace • A ^ (n + 1) - A ^ n := by
      rw [hdet]
      rw [mul_sub, mul_smul_comm]
      simp [pow_succ]

theorem trace_pow_succ_succ_of_det_eq_one
    (A : Matrix (Fin 2) (Fin 2) ℚ) (hdet : A.det = 1) (n : ℕ) :
    (A ^ (n + 2)).trace =
      A.trace * (A ^ (n + 1)).trace - (A ^ n).trace := by
  rw [pow_succ_succ_of_det_eq_one A hdet n, Matrix.trace_sub,
    Matrix.trace_smul]
  rfl

theorem trace_pow_growth_of_two_lt
    (A : Matrix (Fin 2) (Fin 2) ℚ) (hdet : A.det = 1)
    (htrace : 2 < A.trace) :
    ∀ n : ℕ, 2 ≤ (A ^ n).trace ∧ (A ^ n).trace < (A ^ (n + 1)).trace := by
  intro n
  induction n with
  | zero =>
      constructor
      · norm_num [Matrix.trace_fin_two]
      · simpa using! htrace
  | succ n ih =>
      constructor
      · linarith
      · rw [show n + 1 + 1 = n + 2 by omega]
        rw [trace_pow_succ_succ_of_det_eq_one A hdet n]
        nlinarith

theorem no_positive_pow_eq_one_of_two_lt_trace
    (g : RatGL2) (hdet : g.val.det = 1) (htrace : 2 < g.val.trace)
    (m : ℕ) (hm : 0 < m) : g ^ m ≠ 1 := by
  intro hpow
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  have hgrowth := trace_pow_growth_of_two_lt g.val hdet htrace n
  have hcoe := congrArg (fun u : RatGL2 =>
    (u : Matrix (Fin 2) (Fin 2) ℚ)) hpow
  have htracepow : (g.val ^ (n + 1)).trace = 2 := by
    simpa [Matrix.trace_fin_two] using! congrArg Matrix.trace hcoe
  linarith

theorem trace_bounds_of_finite_order
    (g : RatGL2) (hdet : g.val.det = 1)
    (m : ℕ) (hm : 0 < m) (hpow : g ^ m = 1) :
    -2 ≤ g.val.trace ∧ g.val.trace ≤ 2 := by
  constructor
  · by_contra h
    have hnegtrace : 2 < (-g).val.trace := by
      rw [show (-g).val.trace = -g.val.trace by simp [Matrix.trace_neg]]
      linarith
    have hnegdet : (-g).val.det = 1 := by
      simpa [Matrix.det_fin_two] using! hdet
    have hnegpow : (-g) ^ (2 * m) = 1 := by
      calc
        (-g) ^ (2 * m) = ((-g) ^ 2) ^ m := by rw [pow_mul]
        _ = (g ^ 2) ^ m := by simp [pow_two]
        _ = g ^ (2 * m) := by rw [pow_mul]
        _ = g ^ (m * 2) := by rw [Nat.mul_comm]
        _ = (g ^ m) ^ 2 := by rw [pow_mul]
        _ = 1 := by rw [hpow, one_pow]
    exact no_positive_pow_eq_one_of_two_lt_trace (-g) hnegdet hnegtrace
      (2 * m) (Nat.mul_pos (by decide) hm) hnegpow
  · by_contra h
    exact no_positive_pow_eq_one_of_two_lt_trace g hdet
      (show 2 < g.val.trace by linarith) m hm hpow

theorem one_add_pow_of_sq_zero
    (B : Matrix (Fin 2) (Fin 2) ℚ) (hB : B ^ 2 = 0) :
    ∀ n : ℕ, (1 + B) ^ n = 1 + n • B := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih]
      have hBB : B * B = 0 := by simpa [pow_two] using! hB
      have hzero : (n • B) * B = 0 := by
        simpa [AddMonoidHom.mulRight_apply, hBB] using!
          (map_nsmul (AddMonoidHom.mulRight B) n B)
      calc
        (1 + n • B) * (1 + B) =
            1 + B + n • B + (n • B) * B := by noncomm_ring
        _ = 1 + B + n • B := by rw [hzero, add_zero]
        _ = 1 + (n + 1) • B := by rw [add_nsmul, one_nsmul]; abel

theorem eq_one_of_trace_two_det_one_finite_order
    (g : RatGL2) (hdet : g.val.det = 1) (htrace : g.val.trace = 2)
    (m : ℕ) (hm : 0 < m) (hpow : g ^ m = 1) :
    g = 1 := by
  let B : Matrix (Fin 2) (Fin 2) ℚ := g.val - 1
  have hB : B ^ 2 = 0 := by
    calc
      B ^ 2 = g.val ^ 2 - 2 • g.val + 1 := by
        dsimp only [B]
        noncomm_ring
      _ = 0 := by
        rw [square_eq_trace_smul_sub_det_smul, htrace, hdet]
        simp [two_smul]
  have hgval : g.val = 1 + B := by
    dsimp only [B]
    abel
  have hmatrixPow : g.val ^ m = 1 := by
    simpa using! congrArg (fun u : RatGL2 =>
      (u : Matrix (Fin 2) (Fin 2) ℚ)) hpow
  have hmultiple : 1 + m • B = 1 := by
    rw [← one_add_pow_of_sq_zero B hB m, ← hgval]
    exact hmatrixPow
  apply Units.ext
  ext i j
  have hsmul : m • B = 0 := by
    apply add_left_cancel (a := (1 : Matrix (Fin 2) (Fin 2) ℚ))
    simpa using! hmultiple
  have hBij : B i j = 0 := by
    have hentry := congrArg
      (fun A : Matrix (Fin 2) (Fin 2) ℚ => A i j) hsmul
    change (m : ℚ) * B i j = 0 at hentry
    exact (mul_eq_zero.mp hentry).resolve_left (by exact_mod_cast Nat.ne_of_gt hm)
  have := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℚ => A i j) hgval
  simp [hBij] at this
  exact this

theorem trace_sub_two_isAwayFromPIntegralMultiple
    {p : ℕ} {hp : p.Prime} {N : ℕ}
    (g : GeneralLinearTwoAwayFromPMatrixGroup (q := p) (hq := hp))
    (hg : generalLinearTwoAwayFromPMatrixPrincipalCongruent p hp N g) :
    awayFromPIntegralMultiple p hp N (g.val.trace - 2) := by
  have h := AwayFromPIntegralMultiple.add (hg 0 0) (hg 1 1)
  convert h using 1
  rw [Matrix.trace_fin_two]
  norm_num
  ring

theorem det_sub_one_sub_trace_sub_two_isAwayFromPIntegralMultiple_sq
    {p : ℕ} {hp : p.Prime} {N : ℕ}
    (g : GeneralLinearTwoAwayFromPMatrixGroup (q := p) (hq := hp))
    (hg : generalLinearTwoAwayFromPMatrixPrincipalCongruent p hp N g) :
    awayFromPIntegralMultiple p hp (N * N)
      ((g.val.det - 1) - (g.val.trace - 2)) := by
  rcases hg 0 0 with ⟨a, ha, h00⟩
  rcases hg 0 1 with ⟨b, hb, h01⟩
  rcases hg 1 0 with ⟨c, hc, h10⟩
  rcases hg 1 1 with ⟨d, hd, h11⟩
  norm_num at h00 h01 h10 h11
  refine ⟨a * d - b * c, ?_, ?_⟩
  · simpa [sub_eq_add_neg] using!
      RationalAwayFromPIntegralSet.add_mem
        (RationalAwayFromPIntegralSet.mul_mem ha hd)
        (RationalAwayFromPIntegralSet.neg_mem'
          (RationalAwayFromPIntegralSet.mul_mem hb hc))
  · rw [Matrix.det_fin_two, Matrix.trace_fin_two]
    have h00' : g 0 0 = 1 + (N : RationalAwayFromPAdeleRing p hp) * a := by
      linear_combination h00
    have h01' : g 0 1 = (N : RationalAwayFromPAdeleRing p hp) * b := by
      linear_combination h01
    have h10' : g 1 0 = (N : RationalAwayFromPAdeleRing p hp) * c := by
      linear_combination h10
    have h11' : g 1 1 = 1 + (N : RationalAwayFromPAdeleRing p hp) * d := by
      linear_combination h11
    rw [h00', h01', h10', h11']
    push_cast
    ring

theorem trace_conj_units {R : Type*} [CommRing R]
    (a q : Matrix.GeneralLinearGroup (Fin 2) R) :
    ((a⁻¹ * q * a : Matrix.GeneralLinearGroup (Fin 2) R) :
        Matrix (Fin 2) (Fin 2) R).trace = q.val.trace := by
  simpa [mul_assoc] using! Matrix.trace_units_conj a⁻¹ q.val

theorem det_conj_units {R : Type*} [CommRing R]
    (a q : Matrix.GeneralLinearGroup (Fin 2) R) :
    ((a⁻¹ * q * a : Matrix.GeneralLinearGroup (Fin 2) R) :
        Matrix (Fin 2) (Fin 2) R).det = q.val.det := by
  simpa [mul_assoc] using! Matrix.det_units_conj a⁻¹ q.val

theorem finiteAdele_conjugate_trace
    (q : ModularCurveShimura.RationalGL2)
    (a : ModularCurveShimura.FiniteAdelicGL2) :
    (affineGroupPointsMulEquiv (Fin 2) ℚ
      (a⁻¹ * ModularCurveShimura.rationalToFiniteAdeles q * a)).val.trace =
      algebraMap ℚ RationalFiniteAdeleRing
        (affineGroupPointsMulEquiv (Fin 2) ℚ q).val.trace := by
  simp only [map_mul, map_inv]
  rw [StandardModularFullLevelReduction.rationalToFiniteAdeles_matrix,
    trace_conj_units]
  exact (AddMonoidHom.map_trace
    (algebraMap ℚ RationalFiniteAdeleRing) _).symm

theorem awayFromP_conjugate_trace
    (p : ℕ) (hp : p.Prime)
    (q : ModularCurveShimura.RationalGL2)
    (a : ModularCurveShimura.FiniteAdelicGL2) :
    (affineGroupPointsMulEquiv (Fin 2) ℚ
      (generalLinearTwoFiniteAdeleAwayRestrictionPointHom p hp
        (a⁻¹ * ModularCurveShimura.rationalToFiniteAdeles q * a))).val.trace =
      algebraMap ℚ (RationalAwayFromPAdeleRing p hp)
        (affineGroupPointsMulEquiv (Fin 2) ℚ q).val.trace := by
  simp only [map_mul, map_inv]
  rw [rationalToAwayFromPAdeles_matrix,
    trace_conj_units]
  exact (AddMonoidHom.map_trace
    (algebraMap ℚ (RationalAwayFromPAdeleRing p hp)) _).symm

theorem awayFromP_conjugate_det
    (p : ℕ) (hp : p.Prime)
    (q : ModularCurveShimura.RationalGL2)
    (a : ModularCurveShimura.FiniteAdelicGL2) :
    (affineGroupPointsMulEquiv (Fin 2) ℚ
      (generalLinearTwoFiniteAdeleAwayRestrictionPointHom p hp
        (a⁻¹ * ModularCurveShimura.rationalToFiniteAdeles q * a))).val.det =
      algebraMap ℚ (RationalAwayFromPAdeleRing p hp)
        (affineGroupPointsMulEquiv (Fin 2) ℚ q).val.det := by
  simp only [map_mul, map_inv]
  rw [rationalToAwayFromPAdeles_matrix,
    det_conj_units]
  exact (RingHom.map_det
    (algebraMap ℚ (RationalAwayFromPAdeleRing p hp)) _).symm

theorem awayFromP_natCast_mem_integral
    (p : ℕ) (hp : p.Prime) (N : ℕ) :
    (N : RationalAwayFromPAdeleRing p hp) ∈
      rationalAwayFromPIntegralSet p hp := by
  induction N with
  | zero => simpa using! RationalAwayFromPIntegralSet.zero_mem (q := p) (hq := hp)
  | succ N ih =>
      rw [Nat.cast_succ]
      exact RationalAwayFromPIntegralSet.add_mem ih
        (RationalAwayFromPIntegralSet.one_mem (q := p) (hq := hp))

theorem awayFromPIntegralMultiple_of_sq
    {p : ℕ} {hp : p.Prime} {N : ℕ}
    {x : RationalAwayFromPAdeleRing p hp}
    (hx : awayFromPIntegralMultiple p hp (N * N) x) :
    awayFromPIntegralMultiple p hp N x := by
  rcases hx with ⟨a, ha, rfl⟩
  refine ⟨(N : RationalAwayFromPAdeleRing p hp) * a, ?_, ?_⟩
  · exact RationalAwayFromPIntegralSet.mul_mem
      (awayFromP_natCast_mem_integral p hp N) ha
  · push_cast
    ring

theorem rational_trace_isInt_of_conjugate_mem_integral
    (q : ModularCurveShimura.RationalGL2)
    (a : ModularCurveShimura.FiniteAdelicGL2)
    (h : a⁻¹ * ModularCurveShimura.rationalToFiniteAdeles q * a ∈
      generalLinearTwoFiniteAdeleIntegralLevel) :
    (affineGroupPointsMulEquiv (Fin 2) ℚ q).val.trace.isInt := by
  change generalLinearTwoMatrixIntegral
    (affineGroupPointsMulEquiv (Fin 2) ℚ
      (a⁻¹ * ModularCurveShimura.rationalToFiniteAdeles q * a)) at h
  have htrace :
      (affineGroupPointsMulEquiv (Fin 2) ℚ
        (a⁻¹ * ModularCurveShimura.rationalToFiniteAdeles q * a)).val.trace ∈
          rationalFiniteAdeleIntegralSet := by
    rw [Matrix.trace_fin_two]
    exact RationalFiniteAdeleIntegralSet.add_mem (h.1 0 0) (h.1 1 1)
  rw [finiteAdele_conjugate_trace] at htrace
  exact (StandardModularFullLevelReduction.rational_mem_finiteAdeleIntegralSet_iff_isInt _).mp
    htrace

theorem conjugate_away_principal_congruent
    (p : ℕ) (hp : p.Prime) (N : ℕ)
    (q : ModularCurveShimura.RationalGL2)
    (a : ModularCurveShimura.FiniteAdelicGL2)
    (h : a⁻¹ * ModularCurveShimura.rationalToFiniteAdeles q * a ∈
      generalLinearTwoPrimeToPAssembledPrincipalLevel p hp N) :
    generalLinearTwoAwayFromPMatrixPrincipalCongruent p hp N
      (affineGroupPointsMulEquiv (Fin 2) ℚ
        (generalLinearTwoFiniteAdeleAwayRestrictionPointHom p hp
          (a⁻¹ * ModularCurveShimura.rationalToFiniteAdeles q * a))) := by
  have haway := h.2
  change generalLinearTwoFiniteAdeleAwayRestrictionPointHom p hp
      (a⁻¹ * ModularCurveShimura.rationalToFiniteAdeles q * a) ∈
    generalLinearTwoAwayFromPPrincipalLevel p hp N at haway
  exact haway.2

theorem rational_trace_sub_two_isAwayFromPIntegralMultiple_of_conjugate
    (p : ℕ) (hp : p.Prime) (N : ℕ)
    (q : ModularCurveShimura.RationalGL2)
    (a : ModularCurveShimura.FiniteAdelicGL2)
    (h : a⁻¹ * ModularCurveShimura.rationalToFiniteAdeles q * a ∈
      generalLinearTwoPrimeToPAssembledPrincipalLevel p hp N) :
    awayFromPIntegralMultiple p hp N
      (algebraMap ℚ (RationalAwayFromPAdeleRing p hp)
        ((affineGroupPointsMulEquiv (Fin 2) ℚ q).val.trace - 2)) := by
  have ht := trace_sub_two_isAwayFromPIntegralMultiple
    (affineGroupPointsMulEquiv (Fin 2) ℚ
      (generalLinearTwoFiniteAdeleAwayRestrictionPointHom p hp
        (a⁻¹ * ModularCurveShimura.rationalToFiniteAdeles q * a)))
    (conjugate_away_principal_congruent p hp N q a h)
  rw [awayFromP_conjugate_trace] at ht
  convert ht using 1
  rw [map_sub, map_ofNat]

theorem rational_det_sub_one_sub_trace_sub_two_isAwayFromPIntegralMultiple_sq_of_conjugate
    (p : ℕ) (hp : p.Prime) (N : ℕ)
    (q : ModularCurveShimura.RationalGL2)
    (a : ModularCurveShimura.FiniteAdelicGL2)
    (h : a⁻¹ * ModularCurveShimura.rationalToFiniteAdeles q * a ∈
      generalLinearTwoPrimeToPAssembledPrincipalLevel p hp N) :
    awayFromPIntegralMultiple p hp (N * N)
      (algebraMap ℚ (RationalAwayFromPAdeleRing p hp)
        (((affineGroupPointsMulEquiv (Fin 2) ℚ q).val.det - 1) -
          ((affineGroupPointsMulEquiv (Fin 2) ℚ q).val.trace - 2))) := by
  have hd := det_sub_one_sub_trace_sub_two_isAwayFromPIntegralMultiple_sq
    (affineGroupPointsMulEquiv (Fin 2) ℚ
      (generalLinearTwoFiniteAdeleAwayRestrictionPointHom p hp
        (a⁻¹ * ModularCurveShimura.rationalToFiniteAdeles q * a)))
    (conjugate_away_principal_congruent p hp N q a h)
  rw [awayFromP_conjugate_det, awayFromP_conjugate_trace] at hd
  convert hd using 1
  rw [map_sub, map_sub, map_sub, map_one, map_ofNat]

theorem det_eq_one_or_neg_one_of_finite_order
    (g : RatGL2) (m : ℕ) (hm : 0 < m) (hpow : g ^ m = 1) :
    g.val.det = 1 ∨ g.val.det = -1 := by
  have hdetpow : g.val.det ^ m = 1 := by
    simpa using! congrArg
      (fun u : RatGL2 => ((Matrix.GeneralLinearGroup.det u : ℚˣ) : ℚ)) hpow
  have hfin : IsOfFinOrder g.val.det :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hdetpow⟩
  by_cases hnonneg : 0 ≤ g.val.det
  · exact Or.inl (IsOfFinOrder.eq_one hnonneg hfin)
  · exact Or.inr (IsOfFinOrder.eq_neg_one (le_of_not_ge hnonneg) hfin)

theorem rational_det_sub_one_isAwayFromPIntegralMultiple_of_conjugate
    (p : ℕ) (hp : p.Prime) (N : ℕ)
    (q : ModularCurveShimura.RationalGL2)
    (a : ModularCurveShimura.FiniteAdelicGL2)
    (h : a⁻¹ * ModularCurveShimura.rationalToFiniteAdeles q * a ∈
      generalLinearTwoPrimeToPAssembledPrincipalLevel p hp N) :
    awayFromPIntegralMultiple p hp N
      (algebraMap ℚ (RationalAwayFromPAdeleRing p hp)
        ((affineGroupPointsMulEquiv (Fin 2) ℚ q).val.det - 1)) := by
  have hquad := awayFromPIntegralMultiple_of_sq
    (rational_det_sub_one_sub_trace_sub_two_isAwayFromPIntegralMultiple_sq_of_conjugate
      p hp N q a h)
  have htrace :=
    rational_trace_sub_two_isAwayFromPIntegralMultiple_of_conjugate
      p hp N q a h
  have hsum := AwayFromPIntegralMultiple.add hquad htrace
  convert hsum using 1
  simp only [map_sub, map_one]
  ring

theorem rational_conjugate_primeToP_principal_three_torsion_free
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (q : ModularCurveShimura.RationalGL2)
    (a : ModularCurveShimura.FiniteAdelicGL2)
    (hlevel : a⁻¹ * ModularCurveShimura.rationalToFiniteAdeles q * a ∈
      generalLinearTwoPrimeToPAssembledPrincipalLevel p hp 3)
    (m : ℕ) (hm : 0 < m) (hpow : q ^ m = 1) :
    q = 1 := by
  let qmat : RatGL2 := affineGroupPointsMulEquiv (Fin 2) ℚ q
  have hqmatpow : qmat ^ m = 1 := by
    simpa [qmat] using! congrArg (affineGroupPointsMulEquiv (Fin 2) ℚ) hpow
  have htraceInt : qmat.val.trace.isInt := by
    apply rational_trace_isInt_of_conjugate_mem_integral q a
    exact hlevel.1
  let t : ℤ := qmat.val.trace.num
  have htraceEq : qmat.val.trace = (t : ℚ) := by
    exact Rat.eq_num_of_isInt htraceInt
  have htraceMultiple :=
    rational_trace_sub_two_isAwayFromPIntegralMultiple_of_conjugate
      p hp 3 q a hlevel
  have htraceMultipleZ : awayFromPIntegralMultiple p hp 3
      (algebraMap ℚ (RationalAwayFromPAdeleRing p hp) ((t - 2 : ℤ) : ℚ)) := by
    rw [show (t - 2 : ℤ) = t - 2 by rfl, Int.cast_sub, Int.cast_ofNat,
      ← htraceEq]
    exact htraceMultiple
  have hthreeDivTrace : (3 : ℤ) ∣ t - 2 :=
    int_dvd_of_awayFromPIntegralMultiple_algebraMap p hp 3 (by decide)
      (three_coprime_of_prime_five_le p hp hp5) _ htraceMultipleZ
  have hdet : qmat.val.det = 1 := by
    rcases det_eq_one_or_neg_one_of_finite_order qmat m hm hqmatpow with hdet | hdet
    · exact hdet
    · have hdetMultiple :=
        rational_det_sub_one_isAwayFromPIntegralMultiple_of_conjugate
          p hp 3 q a hlevel
      have hdetMultipleZ : awayFromPIntegralMultiple p hp 3
          (algebraMap ℚ (RationalAwayFromPAdeleRing p hp) ((-2 : ℤ) : ℚ)) := by
        rw [show ((-2 : ℤ) : ℚ) = (-1 : ℚ) - 1 by norm_num, ← hdet]
        exact hdetMultiple
      have hthreeDivNegTwo : (3 : ℤ) ∣ -2 :=
        int_dvd_of_awayFromPIntegralMultiple_algebraMap p hp 3 (by decide)
          (three_coprime_of_prime_five_le p hp hp5) _ hdetMultipleZ
      norm_num at hthreeDivNegTwo
  have hboundsQ := trace_bounds_of_finite_order qmat hdet m hm hqmatpow
  rw [htraceEq] at hboundsQ
  have hboundsZ : (-2 : ℤ) ≤ t ∧ t ≤ 2 := by
    constructor
    · exact_mod_cast hboundsQ.1
    · exact_mod_cast hboundsQ.2
  rcases hthreeDivTrace with ⟨u, hu⟩
  have htCases : t = -1 ∨ t = 2 := by omega
  have ht : t = 2 := by
    rcases htCases with ht | ht
    · have hquad :=
        rational_det_sub_one_sub_trace_sub_two_isAwayFromPIntegralMultiple_sq_of_conjugate
          p hp 3 q a hlevel
      change awayFromPIntegralMultiple p hp (3 * 3)
        (algebraMap ℚ (RationalAwayFromPAdeleRing p hp)
          ((qmat.val.det - 1) - (qmat.val.trace - 2))) at hquad
      rw [hdet, htraceEq, ht] at hquad
      have hquadZ : awayFromPIntegralMultiple p hp 9
          (algebraMap ℚ (RationalAwayFromPAdeleRing p hp) ((3 : ℤ) : ℚ)) := by
        norm_num at hquad ⊢
        simpa using! hquad
      have hnineCoprime : Nat.Coprime 9 p := by
        simpa using!
          (Nat.Coprime.pow_left 2 (three_coprime_of_prime_five_le p hp hp5))
      have hnineDivThree : (9 : ℤ) ∣ 3 :=
        int_dvd_of_awayFromPIntegralMultiple_algebraMap p hp 9 (by decide)
          hnineCoprime _ hquadZ
      norm_num at hnineDivThree
    · exact ht
  have htrace : qmat.val.trace = 2 := by
    rw [htraceEq, ht]
    norm_num
  have hqmat : qmat = 1 :=
    eq_one_of_trace_two_det_one_finite_order qmat hdet htrace m hm hqmatpow
  apply (affineGroupPointsMulEquiv (Fin 2) ℚ).injective
  simpa [qmat] using! hqmat

end PrimeToPLevelNeatness

namespace ModularCurveShimura

/-- Every rational torsion element lying in an adelic conjugate of `K` is
trivial.  This is the exact all-conjugates arithmetic freeness condition used
below; it is deliberately named separately from eigenvalue-group neatness. -/
def IsConjugateRationallyTorsionFreeLevel
    (K : Subgroup FiniteAdelicGL2) : Prop :=
  ∀ (q : RationalGL2) (a : FiniteAdelicGL2),
    a⁻¹ * rationalToFiniteAdeles q * a ∈ K →
      ∀ m : ℕ, 0 < m → q ^ m = 1 → q = 1

end ModularCurveShimura

/-- The production level `H_p K^p(3)` has no nontrivial rational torsion in
any finite-adelic conjugate. -/
theorem standardModularCoverPrimeToPLevelThree_isConjugateRationallyTorsionFree
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ModularCurveShimura.IsConjugateRationallyTorsionFreeLevel
      (standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp hp5)).subgroup := by
  intro q a hlevel m hm hpow
  apply PrimeToPLevelNeatness.rational_conjugate_primeToP_principal_three_torsion_free
    p hp hp5 q a
  · exact hlevel
  · exact hm
  · exact hpow

end VasiuICM
