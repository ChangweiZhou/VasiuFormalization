import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Basic

noncomputable section
namespace VasiuICM
open Finset

def finTwoExponent (n m : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 n + Finsupp.single 1 m

@[simp]
theorem finTwoExponent_zero (n m : ℕ) : finTwoExponent n m 0 = n := by simp [finTwoExponent]

@[simp]
theorem finTwoExponent_one (n m : ℕ) : finTwoExponent n m 1 = m := by simp [finTwoExponent]

theorem finTwoExponent_reconstruct (d : Fin 2 →₀ ℕ) : finTwoExponent (d 0) (d 1) = d := by
  ext i
  fin_cases i <;> simp

theorem finTwoExponent_antidiagonal_sum {M : Type*} [AddCommMonoid M]
    (n m : ℕ) (F : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) → M) :
    ∑ d ∈ antidiagonal (finTwoExponent n m), F d =
      ∑ a ∈ antidiagonal n, ∑ b ∈ antidiagonal m,
        F (finTwoExponent a.1 b.1, finTwoExponent a.2 b.2) := by
  classical
  symm
  rw [← Finset.sum_product (f := fun z : (ℕ × ℕ) × (ℕ × ℕ) =>
    F (finTwoExponent z.1.1 z.2.1, finTwoExponent z.1.2 z.2.2))]
  refine Finset.sum_bij (fun z _ =>
    (finTwoExponent z.1.1 z.2.1, finTwoExponent z.1.2 z.2.2)) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hz
    have ha' := Finset.mem_antidiagonal.mp ha
    have hb' := Finset.mem_antidiagonal.mp hb
    apply Finset.mem_antidiagonal.mpr
    ext i
    fin_cases i <;> simp [Finsupp.add_apply, ha', hb']
  · intro a ha b hb hab
    have h00 := congrArg (fun z : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) => z.1 0) hab
    have h01 := congrArg (fun z : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) => z.2 0) hab
    have h10 := congrArg (fun z : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) => z.1 1) hab
    have h11 := congrArg (fun z : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) => z.2 1) hab
    simp only [finTwoExponent_zero, finTwoExponent_one] at h00 h01 h10 h11
    exact Prod.ext (Prod.ext h00 h01) (Prod.ext h10 h11)
  · intro z hz
    have hz' := Finset.mem_antidiagonal.mp hz
    refine ⟨((z.1 0,z.2 0),(z.1 1,z.2 1)), ?_, ?_⟩
    · apply Finset.mem_product.mpr
      constructor
      · apply Finset.mem_antidiagonal.mpr
        simpa only [Finsupp.add_apply,finTwoExponent_zero] using! DFunLike.congr_fun hz' 0
      · apply Finset.mem_antidiagonal.mpr
        simpa only [Finsupp.add_apply,finTwoExponent_one] using! DFunLike.congr_fun hz' 1
    · simp only [finTwoExponent_reconstruct]
  · intro z hz
    rfl

end VasiuICM
