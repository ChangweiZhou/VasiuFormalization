import RequestProject.Reuse.WittFullToFiniteRestrictedMap
import RequestProject.Reuse.WittKappaRestrictedSubring

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance finiteKappaMapLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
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

def wittFiniteTargetKappaMap : S →+* Bn :=
  (wittFullToFiniteRestrictedMap p k n hn).comp (wittFinTwoRestrictedKappa p k)

theorem wittFiniteTargetKappaMap_coe (a : S) :
    (wittFiniteTargetKappaMap p k n hn a : WittVector p Rn) =
      WittVector.map q (wittFinTwoFullWittKappa p k a) := rfl
end VasiuICM
