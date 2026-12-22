import RequestProject.Vasiu.PeriodLatticeHomothetyIntegralMatrix
import Mathlib.Data.ZMod.Basic

/-! Exact reduction of the produced integer scaling matrix from marked
third-period congruences. No determinant sign or Hodge action is assumed. -/
noncomputable section
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.PeriodLatticeMarkedMatrixReduction
open PeriodLatticeHomothetyIntegralMatrix

 theorem coefficients_unique (L : PeriodPair) (a b c d : ℤ)
    (h : (a : ℂ) * L.ω₁ + b * L.ω₂ = c * L.ω₁ + d * L.ω₂) :
    a = c ∧ b = d := by
  have hz : ((a - c : ℤ) : ℝ) • L.ω₁ + ((b - d : ℤ) : ℝ) • L.ω₂ = 0 := by
    simp only [Complex.real_smul]
    push_cast
    linear_combination h
  obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.mp L.indep _ _ hz
  exact ⟨sub_eq_zero.mp (by exact_mod_cast ha), sub_eq_zero.mp (by exact_mod_cast hb)⟩

 theorem third_mem_lattice_coefficients (L : PeriodPair) (a b : ℤ)
    (h : ((a : ℂ) * L.ω₁ + b * L.ω₂) / 3 ∈ L.lattice) :
    3 ∣ a ∧ 3 ∣ b := by
  obtain ⟨m, n, hm⟩ := PeriodPair.mem_lattice.mp h
  have he : (a : ℂ) * L.ω₁ + b * L.ω₂ =
      ((3 * m : ℤ) : ℂ) * L.ω₁ + ((3 * n : ℤ) : ℂ) * L.ω₂ := by
    have hh := (eq_div_iff (by norm_num : (3 : ℂ) ≠ 0)).mp hm
    push_cast
    linear_combination -hh
  obtain ⟨ha,hb⟩ := coefficients_unique L a b (3*m) (3*n) he
  exact ⟨⟨m,ha⟩,⟨n,hb⟩⟩

 theorem scaled_coefficients {L K : PeriodPair} {s : ℂ} (hs : s ≠ 0)
    (hmem : ∀ w : ℂ, w ∈ K.lattice ↔ s*w ∈ L.lattice) (m n : ℤ) :
    s * ((m : ℂ) * K.ω₁ + n * K.ω₂) =
      (((integralMatrix hs hmem) 0 0*m + (integralMatrix hs hmem) 0 1*n : ℤ) : ℂ)*L.ω₁ +
      (((integralMatrix hs hmem) 1 0*m + (integralMatrix hs hmem) 1 1*n : ℤ) : ℂ)*L.ω₂ := by
  obtain ⟨h0,h1⟩ := integralMatrix_periods hs hmem
  push_cast
  linear_combination -(m : ℂ)*h0 - (n : ℂ)*h1

 theorem marked_matrix_reduction {L K : PeriodPair} {s : ℂ} (hs : s ≠ 0)
    (hmem : ∀ w : ℂ, w ∈ K.lattice ↔ s*w ∈ L.lattice)
    (G H : Matrix (Fin 2) (Fin 2) ℤ)
    (hmark : ∀ j : Fin 2,
      (s*((G 0 j : ℂ)*K.ω₁ + (G 1 j : ℂ)*K.ω₂) -
        ((H 0 j : ℂ)*L.ω₁ + (H 1 j : ℂ)*L.ω₂))/3 ∈ L.lattice) :
    (integralMatrix hs hmem).val.map (Int.castRingHom (ZMod 3)) *
      G.map (Int.castRingHom (ZMod 3)) = H.map (Int.castRingHom (ZMod 3)) := by
  have hcol (j : Fin 2) :
      (3 ∣ (integralMatrix hs hmem) 0 0*G 0 j + (integralMatrix hs hmem) 0 1*G 1 j - H 0 j) ∧
      (3 ∣ (integralMatrix hs hmem) 1 0*G 0 j + (integralMatrix hs hmem) 1 1*G 1 j - H 1 j) := by
    apply third_mem_lattice_coefficients
    have hh := hmark j
    rw [scaled_coefficients hs hmem] at hh
    convert hh using 1 <;> push_cast <;> ring
  apply Matrix.ext
  intro i j
  have hzero : (((integralMatrix hs hmem) i 0*G 0 j +
      (integralMatrix hs hmem) i 1*G 1 j - H i j : ℤ) : ZMod 3) = 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr
    fin_cases i
    · exact (hcol j).1
    · exact (hcol j).2
  simpa only [Int.cast_sub, Int.cast_add, Int.cast_mul, sub_eq_zero,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply] using! hzero

#print axioms third_mem_lattice_coefficients
#print axioms marked_matrix_reduction
end VasiuICM.PeriodLatticeMarkedMatrixReduction
