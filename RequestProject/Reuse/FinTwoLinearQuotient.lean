import RequestProject.Reuse.FinTwoLinearIdeal
import RequestProject.Reuse.FinTwoSeriesReadbacks
import RequestProject.Reuse.WittIteratedLinearQuotient
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "A" => PowerSeries W
local notation "S" => MvPowerSeries (Fin 2) W
local notation "T" => PowerSeries A
local instance finTwoQuotientOuterCoefficientAlgebra : Algebra A T := MvPowerSeries.instAlgebra

def finTwoLinearQuotientEquiv :
    (S ⧸ Ideal.span {((p : S) - MvPowerSeries.X 0)}) ≃+* A := by
  have hIJ := finTwoLinearIdeal_map p k
  let eqv : (S ⧸ Ideal.span {((p : S) - MvPowerSeries.X 0)}) ≃+*
      (T ⧸ Ideal.span {((Polynomial.X - Polynomial.C (p : A) : Polynomial A) : T)}) :=
    Ideal.quotientEquiv
      (Ideal.span {((p : S) - MvPowerSeries.X 0)})
      (Ideal.span {((Polynomial.X - Polynomial.C (p : A) : Polynomial A) : T)})
      (finTwoSeriesEquiv : S ≃+* T) hIJ
  exact eqv.trans (wittIteratedLinearQuotientEquiv p k).toRingEquiv

end VasiuICM
