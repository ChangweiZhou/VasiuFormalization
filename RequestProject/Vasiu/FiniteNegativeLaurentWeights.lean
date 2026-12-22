import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.RingTheory.Finiteness.Basic
import Lean.Elab.Tactic.Omega

/-! The actual exceptional all-negative Laurent exponents of a fixed total
weight form a finite set. Their coefficient module is therefore finite over
any commutative ring, including nonreduced rings. -/
noncomputable section
universe u
open scoped BigOperators
namespace VasiuICM

def negativeLaurentWeights (N : ℕ) (d : ℤ) : Set (Fin N → ℤ) :=
  {e | (∀ i, e i < 0) ∧ (∑ i, e i) = d}

theorem negativeLaurentWeights_finite (N : ℕ) (d : ℤ) :
    (negativeLaurentWeights N d).Finite := by
  apply (Set.Finite.pi' (fun _ : Fin N => Set.finite_Icc d (-1))).subset
  intro e he i
  have hsum : (∑ j, e j) ≤ e i := by
    calc
      (∑ j, e j) ≤ ∑ j : Fin N, if j = i then e i else 0 := by
        apply Finset.sum_le_sum
        intro j hj
        by_cases hji : j = i
        · simp [hji]
        · simpa [hji] using! (le_of_lt (he.1 j))
      _ = e i := by simp
  have hlo : d ≤ e i := by simpa only [he.2] using! hsum
  have hhi := he.1 i
  exact ⟨hlo,by omega⟩

def negativeLaurentWeightModule (R : Type u) [CommRing R] (N : ℕ) (d : ℤ) :
    Submodule R ((Fin N → ℤ) →₀ R) :=
  Finsupp.supported R R (negativeLaurentWeights N d)

theorem negativeLaurentWeightModule_finite (R : Type u) [CommRing R] (N : ℕ) (d : ℤ) :
    Module.Finite R (negativeLaurentWeightModule R N d) := by
  apply Module.Finite.of_fg
  rw [negativeLaurentWeightModule, Finsupp.supported_eq_span_single]
  exact Submodule.fg_span ((negativeLaurentWeights_finite N d).image _)

end VasiuICM
#print axioms VasiuICM.negativeLaurentWeights_finite
#print axioms VasiuICM.negativeLaurentWeightModule_finite
