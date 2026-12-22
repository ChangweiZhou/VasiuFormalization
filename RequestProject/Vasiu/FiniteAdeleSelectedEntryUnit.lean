import RequestProject.Concrete.AdelicLevel
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Ring

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

noncomputable section
open IsDedekindDomain Filter
namespace VasiuICM.FiniteAdeleSelectedEntryUnit

abbrev Places := HeightOneSpectrum ℤ
abbrev AdelicMatrix := Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing

variable (G : AdelicMatrixˣ) (idx : Places → Fin 2 × Fin 2)

/-- The selected entry is an actual adele, since there are only four entries. -/
def selected : RationalFiniteAdeleRing :=
  ⟨fun v => G.val (idx v).1 (idx v).2 v, by
    have hall : ∀ᶠ v in Filter.cofinite, ∀ i j : Fin 2,
        G.val i j v ∈ v.adicCompletionIntegers ℚ :=
      Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j => (G.val i j).2))
    exact hall.mono (fun v hv => hv _ _)⟩

theorem inverse_row_identity (v : Places) :
    G.val 0 0 v * G.inv 0 0 v + G.val 0 1 v * G.inv 1 0 v = 1 := by
  have h : G.val 0 0 * G.inv 0 0 + G.val 0 1 * G.inv 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using!
      congrArg (fun M : AdelicMatrix => M 0 0) G.val_inv
  exact congrArg (fun a : RationalFiniteAdeleRing => a v) h

/-- The inverse selected entry is integral wherever the inverse matrix is
integral: use the first row of GG⁻¹=1, not an unproved global unit assertion. -/
theorem inverse_integral_eventually
    (hratio : ∀ v (i j : Fin 2),
      G.val i j v / selected G idx v ∈ v.adicCompletionIntegers ℚ) :
    ∀ᶠ v in Filter.cofinite,
      (selected G idx v)⁻¹ ∈ v.adicCompletionIntegers ℚ := by
  have hall : ∀ᶠ v in Filter.cofinite, ∀ i j : Fin 2,
      G.inv i j v ∈ v.adicCompletionIntegers ℚ :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j => (G.inv i j).2))
  filter_upwards [hall] with v hv
  have hid : (G.val 0 0 v / selected G idx v) * G.inv 0 0 v +
      (G.val 0 1 v / selected G idx v) * G.inv 1 0 v =
      (selected G idx v)⁻¹ := by
    calc
      _ = (G.val 0 0 v * G.inv 0 0 v + G.val 0 1 v * G.inv 1 0 v) *
          (selected G idx v)⁻¹ := by simp only [div_eq_mul_inv]; ring
      _ = _ := by rw [inverse_row_identity G v, one_mul]
  rw [← hid]
  exact (v.adicCompletionIntegers ℚ).add_mem _ _
    ((v.adicCompletionIntegers ℚ).mul_mem _ _ (hratio v 0 0) (hv 0 0))
    ((v.adicCompletionIntegers ℚ).mul_mem _ _ (hratio v 0 1) (hv 1 0))

def selectedInverse
    (hratio : ∀ v (i j : Fin 2),
      G.val i j v / selected G idx v ∈ v.adicCompletionIntegers ℚ) :
    RationalFiniteAdeleRing :=
  ⟨fun v => (selected G idx v)⁻¹, inverse_integral_eventually G idx hratio⟩

/-- Actual restricted-product unit, obtained from the chosen local nonzero
entry and the integral ratios supplied by the maximal-entry calculation. -/
def selectedUnit
    (hne : ∀ v, selected G idx v ≠ 0)
    (hratio : ∀ v (i j : Fin 2),
      G.val i j v / selected G idx v ∈ v.adicCompletionIntegers ℚ) :
    RationalFiniteAdeleRingˣ where
  val := selected G idx
  inv := selectedInverse G idx hratio
  val_inv := by
    apply IsDedekindDomain.FiniteAdeleRing.ext
    intro v
    exact mul_inv_cancel₀ (hne v)
  inv_val := by
    apply IsDedekindDomain.FiniteAdeleRing.ext
    intro v
    exact inv_mul_cancel₀ (hne v)

#print axioms selected
#print axioms inverse_row_identity
#print axioms inverse_integral_eventually
#print axioms selectedUnit
end VasiuICM.FiniteAdeleSelectedEntryUnit
