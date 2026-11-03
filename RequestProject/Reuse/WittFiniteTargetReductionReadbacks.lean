import RequestProject.Reuse.WittFiniteTargetDividedFrobenius
import RequestProject.Reuse.WittRestrictedQuotientReadbacks

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "S" => MvPowerSeries (Fin 2) W
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance finiteReductionReadbackLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q
variable (n : ℕ) (hn : 1≤n)
local notation "A" => Q ⧸ m^n
local notation "B" => wittFiniteTargetRestrictedSubring p k n hn

theorem wittFullToFiniteRestrictedMap_constantCoeff (w : wittFinTwoRestrictedSubring p k) :
    wittFiniteTargetConstantCoeff p k n hn (wittFullToFiniteRestrictedMap p k n hn w) =
      Ideal.Quotient.mk (m^n) (wittRestrictedConstantCoeff p k w) := rfl

theorem wittFullToFiniteRestrictedMap_frobenius (w : wittFinTwoRestrictedSubring p k) :
    wittFullToFiniteRestrictedMap p k n hn (wittFinTwoRestrictedFrobenius p k w) =
      wittFiniteTargetFrobenius p k n hn (wittFullToFiniteRestrictedMap p k n hn w) := by
  apply Subtype.ext
  exact (WittVector.frobenius_isPoly p).map (Ideal.Quotient.mk (m^n)) (w : WittVector p Q)

theorem wittFiniteTargetConstantCoeff_surjective : Function.Surjective (wittFiniteTargetConstantCoeff p k n hn) := by
  intro x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨w,rfl⟩ := wittRestrictedConstantCoeff_surjective p k a
  exact ⟨wittFullToFiniteRestrictedMap p k n hn w, wittFullToFiniteRestrictedMap_constantCoeff p k n hn w⟩

def wittFiniteTargetQuotientEquiv : B ⧸ RingHom.ker (wittFiniteTargetConstantCoeff p k n hn) ≃+* A :=
  (wittFiniteTargetConstantCoeff p k n hn).quotientKerEquivOfSurjective
    (wittFiniteTargetConstantCoeff_surjective p k n hn)

theorem wittFiniteTargetQuotientEquiv_mk (w : B) :
    wittFiniteTargetQuotientEquiv p k n hn (Ideal.Quotient.mk (RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)) w) =
      wittFiniteTargetConstantCoeff p k n hn w := rfl
end VasiuICM
