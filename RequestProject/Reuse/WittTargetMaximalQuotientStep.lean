import RequestProject.Reuse.IdealPowerQuotientStepKernel
import RequestProject.Reuse.WittLinearQuotientLocalIdeal

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance targetMaximalStepLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q

-- Mathlib v4.31: state the ring structures through `Ideal.Quotient.commRing`, so that the
-- map can be fed to `WittVector.map` (which expects the commutative ring structures).
def wittTargetMaximalQuotientStep (n : ℕ) :
    @RingHom (Q ⧸ m^(n+1)) (Q ⧸ m^n)
      (Ideal.Quotient.commRing (m^(n+1))).toCommSemiring.toSemiring.toNonAssocSemiring
      (Ideal.Quotient.commRing (m^n)).toCommSemiring.toSemiring.toNonAssocSemiring :=
  idealPowerQuotientStep Q m n

theorem wittTargetMaximalQuotientStep_mk (n : ℕ) (x : Q) :
    wittTargetMaximalQuotientStep p k n (Ideal.Quotient.mk (m^(n+1)) x) =
      Ideal.Quotient.mk (m^n) x := rfl

theorem wittTargetMaximalQuotientStep_surjective (n : ℕ) :
    Function.Surjective (wittTargetMaximalQuotientStep p k n) :=
  idealPowerQuotientStep_surjective Q m n

theorem wittTargetMaximalQuotientStep_kernel (n : ℕ) :
    RingHom.ker (wittTargetMaximalQuotientStep p k n) =
      Ideal.map (Ideal.Quotient.mk (m^(n+1))) (m^n) :=
  idealPowerQuotientStep_kernel Q m n

theorem wittTargetMaximalQuotientStep_kernel_mul_zero (n : ℕ) (hn : 1 ≤ n)
    (x y : RingHom.ker (wittTargetMaximalQuotientStep p k n)) :
    (x : Q ⧸ m^(n+1)) * (y : Q ⧸ m^(n+1)) = 0 :=
  idealPowerQuotientStep_kernel_mul_zero Q m n hn x y

theorem wittTargetMaximalQuotientStep_kernel_prime_zero (n : ℕ)
    (x : RingHom.ker (wittTargetMaximalQuotientStep p k n)) :
    (p : Q ⧸ m^(n+1)) * (x : Q ⧸ m^(n+1)) = 0 := by
  have hp : (p:Q) ∈ m := by
    rw [wittLinearQuotient_maximalIdeal]
    exact Ideal.subset_span (Set.mem_insert _ _)
  simpa only [map_natCast] using! idealPowerQuotientStep_kernel_annihilator Q m n (p:Q) hp x
end VasiuICM
