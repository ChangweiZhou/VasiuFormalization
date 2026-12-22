import RequestProject.Vasiu.AdjointIntegralValuationSquares
import RequestProject.Vasiu.GL2AdjointFppfCharts
import Mathlib.Data.Finset.Max

/-! Actual maximal-entry scalar normalization over a valued field.
This is local: no scalar is yet assembled into a finite-adelic unit. -/
noncomputable section
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
open scoped WithZero
namespace VasiuICM.GL2Adjoint
variable {F : Type} [Field F]

theorem exists_maximal_entry (v : Valuation F ℤᵐ⁰)
    (g : Matrix.GeneralLinearGroup (Fin 2) F) :
    ∃ i j : Fin 2, g i j ≠ 0 ∧ ∀ a b : Fin 2, v (g a b) ≤ v (g i j) := by
  classical
  obtain ⟨ij, _, hm⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin 2 × Fin 2)) (fun ij => v (g ij.1 ij.2))
    Finset.univ_nonempty
  have hmax : ∀ a b : Fin 2, v (g a b) ≤ v (g ij.1 ij.2) :=
    fun a b => hm (a,b) (Finset.mem_univ _)
  refine ⟨ij.1, ij.2, ?_, hmax⟩
  intro hz
  have hg0 : ∀ a b : Fin 2, g a b = 0 := by
    intro a b
    apply (v.zero_iff (x := g a b)).mp
    apply le_antisymm
    · simpa only [hz, map_zero] using! hmax a b
    · exact bot_le
  have hd : Matrix.det (g : Matrix (Fin 2) (Fin 2) F) = 0 := by
    rw [Matrix.det_fin_two, hg0, hg0, hg0, hg0]
    simp
  exact (Matrix.GeneralLinearGroup.det g).ne_zero hd

/-- Ratios to the selected maximal nonzero entry are integral. -/
theorem maximal_entry_ratios_integral (v : Valuation F ℤᵐ⁰)
    (g : Matrix.GeneralLinearGroup (Fin 2) F) (i j : Fin 2)
    (hij : g i j ≠ 0) (hm : ∀ a b : Fin 2, v (g a b) ≤ v (g i j)) :
    ∀ a b : Fin 2, v (g a b / g i j) ≤ 1 := by
  intro a b
  rw [v.map_div]
  exact (div_le_one₀ (v.pos_iff.mpr hij)).mpr (hm a b)

theorem scalar_mul_entry (u : Fˣ) (g : Matrix.GeneralLinearGroup (Fin 2) F)
    (i j : Fin 2) :
    (Matrix.GeneralLinearGroup.scalar (Fin 2) u * g) i j = (u : F) * g i j := by
  change (Matrix.diagonal (fun _ : Fin 2 => (u : F)) *
    (g : Matrix (Fin 2) (Fin 2) F)) i j = _
  rw [← Matrix.smul_eq_diagonal_mul]
  rfl

/-- A unit determinant and integral matrix entries also force integral inverse
entries, by the native adjugate identity. -/
theorem inverse_entries_integral_of_det_valuation_one
    (v : Valuation F ℤᵐ⁰) (g : Matrix.GeneralLinearGroup (Fin 2) F)
    (hg : ∀ i j : Fin 2, v (g i j) ≤ 1)
    (hd : v (Matrix.det (g : Matrix (Fin 2) (Fin 2) F)) = 1) :
    ∀ i j : Fin 2, v ((g⁻¹) i j) ≤ 1 := by
  intro i j
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M i j)
    (det_smul_inv_eq_adjugate g)
  change Matrix.det (g : Matrix (Fin 2) (Fin 2) F) * ((g⁻¹) i j) =
    Matrix.adjugate (g : Matrix (Fin 2) (Fin 2) F) i j at h
  have hv := congrArg v h
  rw [map_mul, hd, one_mul] at hv
  rw [hv]
  fin_cases i <;> fin_cases j
  · simpa [Matrix.adjugate_fin_two] using! hg 1 1
  · simpa [Matrix.adjugate_fin_two, v.map_neg] using! hg 0 1
  · simpa [Matrix.adjugate_fin_two, v.map_neg] using! hg 1 0
  · simpa [Matrix.adjugate_fin_two] using! hg 0 0

/-- The actual maximal-entry scalar corrects a matrix with integral adjoint
representation to an integral matrix with integral inverse, at every prime. -/
theorem exists_scalar_integral_of_adjoint_integral
    (v : Valuation F ℤᵐ⁰) (g : Matrix.GeneralLinearGroup (Fin 2) F)
    (hAd : ∀ i j : Fin 3,
      v ((representation F g : Matrix (Fin 3) (Fin 3) F) i j) ≤ 1) :
    ∃ u : Fˣ,
      (∀ i j : Fin 2, v ((Matrix.GeneralLinearGroup.scalar (Fin 2) u * g) i j) ≤ 1) ∧
      (∀ i j : Fin 2, v (((Matrix.GeneralLinearGroup.scalar (Fin 2) u * g)⁻¹) i j) ≤ 1) := by
  obtain ⟨i,j,hij,hm⟩ := exists_maximal_entry v g
  let u : Fˣ := (Units.mk0 (g i j) hij)⁻¹
  let g' := Matrix.GeneralLinearGroup.scalar (Fin 2) u * g
  have he : ∀ a b : Fin 2, g' a b = g a b / g i j := by
    intro a b
    rw [scalar_mul_entry]
    simp [u, div_eq_mul_inv, mul_comm]
  have hg' : ∀ a b : Fin 2, v (g' a b) ≤ 1 := by
    intro a b
    rw [he]
    exact maximal_entry_ratios_integral v g i j hij hm a b
  have hAd' : ∀ a b : Fin 3,
      v ((representation F g' : Matrix (Fin 3) (Fin 3) F) a b) ≤ 1 := by
    intro a b
    simpa only [g', map_mul, representation_scalar, one_mul] using! hAd a b
  have hunit : v (g' i j) = 1 := by rw [he, div_self hij, map_one]
  exact ⟨u, hg', inverse_entries_integral_of_det_valuation_one v g' hg'
    (normalized_det_valuation_eq_one v g' hg' hAd' i j hunit)⟩

#print axioms exists_maximal_entry
#print axioms maximal_entry_ratios_integral
#print axioms inverse_entries_integral_of_det_valuation_one
#print axioms exists_scalar_integral_of_adjoint_integral
end VasiuICM.GL2Adjoint
