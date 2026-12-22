import RequestProject.Reuse.WittFiniteTargetKappaMap
import RequestProject.Reuse.WittFullKappaTeichmullerGenerators
import Mathlib.Tactic.FinCases

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance finiteKappaGeneratorsLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q
local notation "π" => Ideal.Quotient.mk (Ideal.span {E})
variable (n : ℕ) (hn : 1≤n)
local notation "Bn" => wittFiniteTargetRestrictedSubring p k n hn
local notation "Rn" => Q ⧸ m^n
-- Mathlib v4.31: state the map through `Ideal.Quotient.commRing`, the structure that
-- `WittVector.map` expects.
local notation "q" => (Ideal.Quotient.mk (m^n) : @RingHom Q Rn _
  (@Semiring.toNonAssocSemiring _ (@CommSemiring.toSemiring _
    (@CommRing.toCommSemiring _ (Ideal.Quotient.commRing (m^n))))))

theorem wittFiniteTargetKappaMap_X (i : Fin 2) :
    (wittFiniteTargetKappaMap p k n hn (MvPowerSeries.X i) : WittVector p Rn) =
      WittVector.teichmuller p (q (π (MvPowerSeries.X i))) := by
  have hc := wittFiniteTargetKappaMap_coe p k n hn (MvPowerSeries.X i)
  have hx := congrArg (WittVector.map q) (wittFinTwoFullWittKappa_X p k i)
  have ht := WittVector.map_teichmuller p q (π (MvPowerSeries.X i))
  exact hc.trans (hx.trans ht)

theorem wittFiniteTargetKappa_variable_mem_maximal (i : Fin 2) :
    π (MvPowerSeries.X i) ∈ m := by
  rw [wittLinearQuotient_maximalIdeal]
  fin_cases i
  · have h := wittFinTwoQuotient_X_zero p k
    have hm : (p : Q) ∈ Ideal.span {(p : Q), π (MvPowerSeries.X (1 : Fin 2))} := Ideal.subset_span (by simp)
    exact h.symm ▸ hm
  · exact Ideal.subset_span (by simp)
end VasiuICM
