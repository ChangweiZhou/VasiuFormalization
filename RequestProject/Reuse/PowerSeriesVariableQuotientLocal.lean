import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable section
namespace VasiuICM
variable (ι R : Type*) [CommRing R] [Nontrivial R]
local notation "S" => MvPowerSeries ι R
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : ι → S))

theorem powerSeries_variablePower_ne_top (n : ℕ) (hn : 1 ≤ n) : J^n ≠ ⊤ := by
  have hJ : J ≤ RingHom.ker (MvPowerSeries.constantCoeff : S →+* R) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact MvPowerSeries.constantCoeff_X i
  intro h
  have h1 : (1:S) ∈ J^n := by rw [h]; trivial
  have hh := hJ (Ideal.pow_le_self (by omega : n ≠ 0) h1)
  have hz : (1:R) = 0 := by simpa only [RingHom.mem_ker, map_one] using! hh
  exact one_ne_zero hz

theorem powerSeries_variableQuotient_local [IsLocalRing R] (n : ℕ) (hn : 1 ≤ n) :
    Nontrivial (S ⧸ J^n) ∧ IsLocalRing (S ⧸ J^n) := by
  have hN : Nontrivial (S ⧸ J^n) := Ideal.Quotient.nontrivial_iff.mpr (powerSeries_variablePower_ne_top ι R n hn)
  letI := hN
  exact ⟨hN, IsLocalRing.of_surjective' (Ideal.Quotient.mk (J^n)) Ideal.Quotient.mk_surjective⟩

end VasiuICM
