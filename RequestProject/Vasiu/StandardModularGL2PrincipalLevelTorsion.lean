import RequestProject.Vasiu.StandardModularGL2PrincipalLevel
import RequestProject.Vasiu.StandardModularFullLevelReduction
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo

/-!
# Arithmetic torsion-freeness of the modular principal level

This file proves the rank-two Minkowski lemma needed by the fine modular
level.  An integral `2 × 2` unit congruent to the identity modulo `3` and of
finite order is the identity.  The proof is internal:

* Cayley-Hamilton gives the recurrence for traces of powers;
* a finite-order determinant-one matrix has trace between `-2` and `2`;
* congruence modulo `3` leaves traces `-1` and `2`;
* trace `-1` contradicts the determinant equation modulo `9`;
* trace `2` makes `A - 1` square-zero, and finite order in characteristic
  zero then forces `A - 1 = 0`.

The final theorem transports this statement through the actual represented
diagonal map `GL₂(ℚ) → GL₂(A_f)`.  It is deliberately called rational
arithmetic torsion-freeness, not adelic neatness: the stronger all-conjugates
condition is a separate theorem.
-/

namespace VasiuICM
namespace PrincipalLevelTorsion

open scoped BigOperators

abbrev IntGL2 := Matrix.GeneralLinearGroup (Fin 2) ℤ

theorem square_eq_trace_smul_sub_det_smul
    (A : Matrix (Fin 2) (Fin 2) ℤ) :
    A ^ 2 = A.trace • A - A.det • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j
  change (A ^ 2) i j = A.trace * A i j - A.det *
    (1 : Matrix (Fin 2) (Fin 2) ℤ) i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace_fin_two, Matrix.det_fin_two,
      Fin.sum_univ_two, pow_two] <;> ring

theorem pow_succ_succ_of_det_eq_one
    (A : Matrix (Fin 2) (Fin 2) ℤ) (hdet : A.det = 1) (n : ℕ) :
    A ^ (n + 2) = A.trace • A ^ (n + 1) - A ^ n := by
  calc
    A ^ (n + 2) = A ^ n * A ^ 2 := by rw [pow_add]
    _ = A ^ n * (A.trace • A - A.det •
        (1 : Matrix (Fin 2) (Fin 2) ℤ)) := by
      rw [square_eq_trace_smul_sub_det_smul]
    _ = A.trace • A ^ (n + 1) - A ^ n := by
      rw [hdet]
      rw [mul_sub, mul_smul_comm]
      simp [pow_succ]

theorem trace_pow_succ_succ_of_det_eq_one
    (A : Matrix (Fin 2) (Fin 2) ℤ) (hdet : A.det = 1) (n : ℕ) :
    (A ^ (n + 2)).trace =
      A.trace * (A ^ (n + 1)).trace - (A ^ n).trace := by
  rw [pow_succ_succ_of_det_eq_one A hdet n, Matrix.trace_sub,
    Matrix.trace_smul]
  rfl

theorem trace_pow_growth_of_three_le
    (A : Matrix (Fin 2) (Fin 2) ℤ) (hdet : A.det = 1)
    (htrace : 3 ≤ A.trace) :
    ∀ n : ℕ, 2 ≤ (A ^ n).trace ∧ (A ^ n).trace < (A ^ (n + 1)).trace := by
  intro n
  induction n with
  | zero =>
      constructor
      · simp
      · simpa using! htrace
  | succ n ih =>
      constructor
      · omega
      · rw [show n + 1 + 1 = n + 2 by omega]
        rw [trace_pow_succ_succ_of_det_eq_one A hdet n]
        nlinarith

theorem no_positive_pow_eq_one_of_three_le_trace
    (g : IntGL2) (hdet : g.val.det = 1) (htrace : 3 ≤ g.val.trace)
    (m : ℕ) (hm : 0 < m) : g ^ m ≠ 1 := by
  intro hpow
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  have hgrowth := trace_pow_growth_of_three_le g.val hdet htrace n
  have hcoe := congrArg (fun u : IntGL2 =>
    (u : Matrix (Fin 2) (Fin 2) ℤ)) hpow
  have htracepow : (g.val ^ (n + 1)).trace = 2 := by
    simpa using! congrArg Matrix.trace hcoe
  omega

theorem trace_bounds_of_finite_order
    (g : IntGL2) (hdet : g.val.det = 1)
    (m : ℕ) (hm : 0 < m) (hpow : g ^ m = 1) :
    -2 ≤ g.val.trace ∧ g.val.trace ≤ 2 := by
  constructor
  · by_contra h
    have ht : g.val.trace ≤ -3 := by omega
    have hnegtrace : 3 ≤ (-g).val.trace := by
      rw [show (-g).val.trace = -g.val.trace by simp [Matrix.trace_neg]]
      omega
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
    exact no_positive_pow_eq_one_of_three_le_trace (-g) hnegdet hnegtrace
      (2 * m) (Nat.mul_pos (by decide) hm) hnegpow
  · by_contra h
    exact no_positive_pow_eq_one_of_three_le_trace g hdet
      (show 3 ≤ g.val.trace by omega) m hm hpow

/-- Entrywise congruence to the identity for an integral `GL₂` matrix. -/
def IsPrincipalCongruent (N : ℕ) (g : IntGL2) : Prop :=
  ∀ i j : Fin 2, (N : ℤ) ∣
    g i j - if i = j then 1 else 0

theorem det_sub_one_dvd_of_principal_congruent
    {N : ℕ} (g : IntGL2) (hg : IsPrincipalCongruent N g) :
    (N : ℤ) ∣ g.val.det - 1 := by
  rcases hg 0 0 with ⟨a, ha⟩
  rcases hg 0 1 with ⟨b, hb⟩
  rcases hg 1 0 with ⟨c, hc⟩
  rcases hg 1 1 with ⟨d, hd⟩
  norm_num at ha hb hc hd
  refine ⟨a + d + (N : ℤ) * a * d - (N : ℤ) * b * c, ?_⟩
  rw [Matrix.det_fin_two]
  have h00 : g 0 0 = 1 + (N : ℤ) * a := by omega
  have h01 : g 0 1 = (N : ℤ) * b := by omega
  have h10 : g 1 0 = (N : ℤ) * c := by omega
  have h11 : g 1 1 = 1 + (N : ℤ) * d := by omega
  rw [h00, h01, h10, h11]
  ring

theorem trace_sub_two_dvd_of_principal_congruent
    {N : ℕ} (g : IntGL2) (hg : IsPrincipalCongruent N g) :
    (N : ℤ) ∣ g.val.trace - 2 := by
  rcases hg 0 0 with ⟨a, ha⟩
  rcases hg 1 1 with ⟨d, hd⟩
  norm_num at ha hd
  refine ⟨a + d, ?_⟩
  rw [Matrix.trace_fin_two]
  linear_combination ha + hd

theorem det_eq_one_of_principal_three
    (g : IntGL2) (hg : IsPrincipalCongruent 3 g) :
    g.val.det = 1 := by
  rcases Int.units_eq_one_or (Matrix.GeneralLinearGroup.det g) with h | h
  · simpa using! congrArg Units.val h
  · have hdet : g.val.det = -1 := by
      simpa using! congrArg Units.val h
    have hdiv := det_sub_one_dvd_of_principal_congruent g hg
    rw [hdet] at hdiv
    norm_num at hdiv

theorem trace_eq_two_of_principal_three_finite_order
    (g : IntGL2) (hg : IsPrincipalCongruent 3 g)
    (m : ℕ) (hm : 0 < m) (hpow : g ^ m = 1) :
    g.val.trace = 2 := by
  have hdet := det_eq_one_of_principal_three g hg
  have hbounds := trace_bounds_of_finite_order g hdet m hm hpow
  rcases trace_sub_two_dvd_of_principal_congruent g hg with ⟨a, ha⟩
  have hvalues : g.val.trace = -1 ∨ g.val.trace = 2 := by omega
  rcases hvalues with htrace | htrace
  · exfalso
    rcases hg 0 0 with ⟨a, ha⟩
    rcases hg 0 1 with ⟨b, hb⟩
    rcases hg 1 0 with ⟨c, hc⟩
    rcases hg 1 1 with ⟨d, hd⟩
    norm_num at ha hb hc hd
    have h00 : g 0 0 = 1 + 3 * a := by omega
    have h01 : g 0 1 = 3 * b := by omega
    have h10 : g 1 0 = 3 * c := by omega
    have h11 : g 1 1 = 1 + 3 * d := by omega
    have hbad : 3 * (a * d - b * c) = 1 := by
      rw [Matrix.det_fin_two, h00, h01, h10, h11] at hdet
      rw [Matrix.trace_fin_two, h00, h11] at htrace
      nlinarith
    have : (3 : ℤ) ∣ 1 := ⟨a * d - b * c, hbad.symm⟩
    norm_num at this
  · exact htrace

theorem one_add_pow_of_sq_zero
    (B : Matrix (Fin 2) (Fin 2) ℤ) (hB : B ^ 2 = 0) :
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

theorem eq_one_of_principal_three_finite_order
    (g : IntGL2) (hg : IsPrincipalCongruent 3 g)
    (m : ℕ) (hm : 0 < m) (hpow : g ^ m = 1) :
    g = 1 := by
  have hdet := det_eq_one_of_principal_three g hg
  have htrace := trace_eq_two_of_principal_three_finite_order g hg m hm hpow
  let B : Matrix (Fin 2) (Fin 2) ℤ := g.val - 1
  have hB : B ^ 2 = 0 := by
    calc
      B ^ 2 = g.val ^ 2 - 2 • g.val + 1 := by
        dsimp only [B]
        noncomm_ring
      _ = 0 := by
        rw [square_eq_trace_smul_sub_det_smul, htrace, hdet]
        simp
  have hgval : g.val = 1 + B := by
    dsimp only [B]
    abel
  have hmatrixPow : g.val ^ m = 1 := by
    simpa using! congrArg (fun u : IntGL2 =>
      (u : Matrix (Fin 2) (Fin 2) ℤ)) hpow
  have hmultiple : 1 + m • B = 1 := by
    rw [← one_add_pow_of_sq_zero B hB m, ← hgval]
    exact hmatrixPow
  apply Units.ext
  ext i j
  have hsmul : m • B = 0 := by
    apply add_left_cancel (a := (1 : Matrix (Fin 2) (Fin 2) ℤ))
    simpa using! hmultiple
  have hBij : B i j = 0 := by
    have hentry := congrArg
      (fun A : Matrix (Fin 2) (Fin 2) ℤ => A i j) hsmul
    change m • B i j = 0 at hentry
    exact (nsmul_eq_zero_iff_right (a := B i j) (Nat.ne_of_gt hm)).mp hentry
  have := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ => A i j) hgval
  simp [hBij] at this
  exact this

open StandardModularFullLevelReduction

/-- Adelic divisibility of a diagonal integer by `N` reflects ordinary
integer divisibility. -/
theorem int_dvd_of_finiteAdeleIntegralMultiple_algebraMap
    (N : ℕ) (hN : N ≠ 0) (z : ℤ)
    (hz : finiteAdeleIntegralMultiple N
      (algebraMap ℚ RationalFiniteAdeleRing (z : ℚ))) :
    (N : ℤ) ∣ z := by
  rcases hz with ⟨a, ha, hza⟩
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  have hquot :
      algebraMap ℚ RationalFiniteAdeleRing ((z : ℚ) / (N : ℚ)) = a := by
    calc
      algebraMap ℚ RationalFiniteAdeleRing ((z : ℚ) / (N : ℚ)) =
          algebraMap ℚ RationalFiniteAdeleRing (z : ℚ) *
            algebraMap ℚ RationalFiniteAdeleRing ((N : ℚ)⁻¹) := by
        rw [div_eq_mul_inv, map_mul]
      _ = ((N : RationalFiniteAdeleRing) * a) *
            algebraMap ℚ RationalFiniteAdeleRing ((N : ℚ)⁻¹) := by rw [hza]
      _ = a := by
        rw [show (N : RationalFiniteAdeleRing) =
          algebraMap ℚ RationalFiniteAdeleRing (N : ℚ) by simp]
        rw [mul_assoc, mul_comm a, ← mul_assoc, ← map_mul,
          mul_inv_cancel₀ hNq, map_one, one_mul]
  have hqint : ((z : ℚ) / (N : ℚ)).isInt :=
    (rational_mem_finiteAdeleIntegralSet_iff_isInt _).mp (by
      rw [hquot]
      exact ha)
  let q : ℚ := (z : ℚ) / (N : ℚ)
  refine ⟨q.num, ?_⟩
  have hqeq : q = (q.num : ℚ) := Rat.eq_num_of_isInt hqint
  have hzq : (z : ℚ) = (N : ℚ) * (q.num : ℚ) := by
    dsimp only [q] at hqeq
    field_simp [hNq] at hqeq
    exact hqeq
  exact_mod_cast hzq

theorem integralMatrixToRationals_injective :
    Function.Injective integralMatrixToRationals := by
  intro a b h
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  have hij := congrArg (fun g : RationalMatrixGL2 => g i j) h
  change ((a i j : ℤ) : ℚ) = ((b i j : ℤ) : ℚ) at hij
  exact_mod_cast hij

theorem rational_mem_principal_three_exists_integral
    (q : ModularCurveShimura.RationalGL2)
    (hq : ModularCurveShimura.rationalToFiniteAdeles q ∈
      generalLinearTwoFiniteAdelePrincipalLevel 3) :
    ∃ z : IntGL2,
      integralMatrixToRationals z =
          GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ q ∧
        IsPrincipalCongruent 3 z := by
  let qmat : RationalMatrixGL2 :=
    GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ q
  have hqmatrix :
      rationalMatrixToFiniteAdeles qmat ∈
        generalLinearTwoMatrixPrincipalLevel 3 := by
    change GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
      (ModularCurveShimura.rationalToFiniteAdeles q) ∈
        generalLinearTwoMatrixPrincipalLevel 3 at hq
    rw [rationalToFiniteAdeles_matrix] at hq
    exact hq
  obtain ⟨z, hz⟩ :=
    (rationalMatrix_mem_integral_iff_exists_integral qmat).mp hqmatrix.1
  refine ⟨z, hz, ?_⟩
  intro i j
  have hc := hqmatrix.2 i j
  rw [← hz] at hc
  have hc' : finiteAdeleIntegralMultiple 3
      (algebraMap ℚ RationalFiniteAdeleRing
        ((z i j - if i = j then 1 else 0 : ℤ) : ℚ)) := by
    simpa [rationalMatrixToFiniteAdeles, integralMatrixToRationals,
      map_sub] using hc
  exact int_dvd_of_finiteAdeleIntegralMultiple_algebraMap 3 (by decide) _ hc'

/-- The rational arithmetic subgroup cut out by `K(3)` is torsion-free. -/
theorem rational_principal_three_torsion_free
    (q : ModularCurveShimura.RationalGL2)
    (hq : ModularCurveShimura.rationalToFiniteAdeles q ∈
      generalLinearTwoFiniteAdelePrincipalLevel 3)
    (m : ℕ) (hm : 0 < m) (hpow : q ^ m = 1) :
    q = 1 := by
  obtain ⟨z, hz, hzcong⟩ := rational_mem_principal_three_exists_integral q hq
  have hqmatpow :
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ q) ^ m = 1 := by
    simpa using! congrArg
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ) hpow
  have hzpow : z ^ m = 1 := by
    apply integralMatrixToRationals_injective
    rw [map_pow, hz, hqmatpow, map_one]
  have hzone := eq_one_of_principal_three_finite_order z hzcong m hm hzpow
  apply (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).injective
  rw [← hz, hzone, map_one]
  simp

end PrincipalLevelTorsion

namespace ModularCurveShimura

/-- Rational arithmetic torsion-freeness for a finite-adelic modular level. -/
def IsRationallyTorsionFreeLevel (K : Subgroup FiniteAdelicGL2) : Prop :=
  ∀ q : RationalGL2, rationalToFiniteAdeles q ∈ K →
    ∀ m : ℕ, 0 < m → q ^ m = 1 → q = 1

theorem principalLevelThree_isRationallyTorsionFree :
    IsRationallyTorsionFreeLevel
      (generalLinearTwoFiniteAdelePrincipalLevel 3) := by
  intro q hq m hm hpow
  exact PrincipalLevelTorsion.rational_principal_three_torsion_free
    q hq m hm hpow

end ModularCurveShimura
end VasiuICM
