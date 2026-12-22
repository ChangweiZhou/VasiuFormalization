import RequestProject.Reuse.WittFiniteTargetKappaKernel

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance finiteKappaQuotientLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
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
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))

def wittFiniteTargetKappaQuotient : (S ⧸ J^n) →+* Bn :=
  Ideal.Quotient.lift (J^n) (wittFiniteTargetKappaMap p k n hn)
    (fun a ha => wittFiniteTargetKappaMap_coordinate_power_le_kernel p k n hn ha)

theorem wittFiniteTargetKappaQuotient_mk (a : S) :
    wittFiniteTargetKappaQuotient p k n hn (Ideal.Quotient.mk (J^n) a) =
      wittFiniteTargetKappaMap p k n hn a := rfl
end VasiuICM
