import RequestProject.Reuse.WittFiniteTargetReductionReadbacks
import RequestProject.Reuse.WittRestrictedDividedFrobenius

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))
local instance fullToFiniteDividedLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q
variable (n : ℕ) (hn : 1≤n)
local notation "Bn" => wittFiniteTargetRestrictedSubring p k n hn
local notation "In" => RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
local notation "Bfull" => wittFinTwoRestrictedSubring p k
local notation "Ifull" => RingHom.ker (wittRestrictedConstantCoeff p k)
local notation "Sn" => S ⧸ J^n
local notation "Hn" => Ideal.span {Ideal.Quotient.mk (J^n) E}

def wittFullToFiniteKernelMap : Ifull →ₛₗ[wittFullToFiniteRestrictedMap p k n hn] In where
  toFun z := ⟨wittFullToFiniteRestrictedMap p k n hn (z:Bfull), by
    have hc := wittFullToFiniteRestrictedMap_constantCoeff p k n hn (z:Bfull)
    have hz := congrArg (Ideal.Quotient.mk (m^n)) z.property
    exact hc.trans (hz.trans (map_zero _))⟩
  map_add' z w := by
    apply Subtype.ext
    exact map_add (wittFullToFiniteRestrictedMap p k n hn) (z:Bfull) (w:Bfull)
  map_smul' a z := by
    apply Subtype.ext
    exact map_mul (wittFullToFiniteRestrictedMap p k n hn) a (z:Bfull)

theorem wittFullToFiniteKernelMap_coe (z : Ifull) :
    (wittFullToFiniteKernelMap p k n hn z : Bn) =
      wittFullToFiniteRestrictedMap p k n hn (z:Bfull) := rfl

theorem wittFullToFiniteRestrictedMap_divided (hp : 3≤p) (z : Ifull) :
    wittFullToFiniteRestrictedMap p k n hn (wittRestrictedDividedFrobenius p k hp z) =
      wittFiniteTargetDividedFrobenius p k n hn hp (wittFullToFiniteKernelMap p k n hn z) := by
  apply Subtype.ext
  apply WittVector.ext
  intro i
  rfl
end VasiuICM
