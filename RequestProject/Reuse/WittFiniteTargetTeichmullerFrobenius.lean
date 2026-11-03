import RequestProject.Reuse.WittFrobeniusTeichmullerSurjective
import RequestProject.Reuse.WittTargetMaximalQuotientStep
import RequestProject.Reuse.WittLinearQuotientPrimeRegular

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance finiteTeichFrobeniusLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q

theorem wittFiniteTarget_frobenius_teichmuller (n : ℕ) (a : Q ⧸ m^n) :
    WittVector.frobenius (WittVector.teichmuller p a) = WittVector.teichmuller p (a^p) :=
  wittFrobenius_teichmuller_surjective p Q _ (Ideal.Quotient.mk (m^n))
    Ideal.Quotient.mk_surjective (wittLinearQuotient_prime_regular p k) a
end VasiuICM
