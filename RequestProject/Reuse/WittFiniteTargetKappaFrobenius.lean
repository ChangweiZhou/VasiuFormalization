import RequestProject.Reuse.WittFiniteTargetKappaQuotient
import RequestProject.Reuse.WittFiniteTargetReductionReadbacks
import RequestProject.Reuse.WittRestrictedSubringFrobenius
import RequestProject.Reuse.WittCoordinateQuotientOperators

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance finiteKappaFrobeniusLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q
local notation "π" => Ideal.Quotient.mk (Ideal.span {E})
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))
variable (n : ℕ) (hn : 1≤n)
local notation "Bn" => wittFiniteTargetRestrictedSubring p k n hn
local notation "Rn" => Q ⧸ m^n
-- Mathlib v4.31: state the map through `Ideal.Quotient.commRing`, the structure that
-- `WittVector.map` expects.
local notation "q" => (Ideal.Quotient.mk (m^n) : @RingHom Q Rn _
  (@Semiring.toNonAssocSemiring _ (@CommSemiring.toSemiring _
    (@CommRing.toCommSemiring _ (Ideal.Quotient.commRing (m^n))))))
local notation "Sn" => S ⧸ J^n
local notation "In" => RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
local notation "Hn" => Ideal.span {Ideal.Quotient.mk (J^n) E}

theorem wittFiniteTargetKappaMap_frobenius (a : S) :
    wittFiniteTargetFrobenius p k n hn (wittFiniteTargetKappaMap p k n hn a) =
      wittFiniteTargetKappaMap p k n hn (wittPowerSeriesFrobenius 2 p k a) := by
  have hr := wittFullToFiniteRestrictedMap_frobenius p k n hn (wittFinTwoRestrictedKappa p k a)
  have hk := congrArg (wittFullToFiniteRestrictedMap p k n hn)
    (wittFinTwoRestrictedKappa_frobenius p k a)
  exact hr.symm.trans hk

theorem wittFiniteTargetKappaQuotient_frobenius (a : Sn) :
    wittFiniteTargetFrobenius p k n hn (wittFiniteTargetKappaQuotient p k n hn a) =
      wittFiniteTargetKappaQuotient p k n hn (wittCoordinateQuotientFrobenius p k n a) := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  exact wittFiniteTargetKappaMap_frobenius p k n hn a
end VasiuICM
