import RequestProject.Reuse.WittCoordinateIdealFrobenius
import RequestProject.Reuse.QuotientRegularOfSaturated
import RequestProject.Reuse.RegularPrincipalIdealCoordinate

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))
local notation "σ" => wittPowerSeriesFrobenius 2 p k

theorem wittCoordinateQuotient_relation_regular (n : ℕ) :
    IsRegular (Ideal.Quotient.mk (J^n) E) :=
  quotient_regular_of_saturated S (J^n) E (fun f hf =>
    (wittCoordinateIdeal_relation_saturated p k n f).mp hf)

theorem wittCoordinateIdeal_frobenius_preserves (n : ℕ) : J^n ≤ (J^n).comap σ := by
  intro f hf
  change σ f ∈ J^n
  apply (Ideal.pow_le_pow_right (show n ≤ p*n by
    have := (Fact.out : p.Prime).one_lt
    nlinarith))
  exact wittCoordinateIdeal_frobenius_mem p k n f hf

def wittCoordinateQuotientFrobenius (n : ℕ) : S ⧸ J^n →+* S ⧸ J^n :=
  Ideal.quotientMap (J^n) σ (wittCoordinateIdeal_frobenius_preserves p k n)

theorem wittCoordinateQuotientFrobenius_mk (n : ℕ) (f : S) :
    wittCoordinateQuotientFrobenius p k n (Ideal.Quotient.mk (J^n) f) =
      Ideal.Quotient.mk (J^n) (σ f) := rfl

def wittCoordinateQuotientRelationCoordinate (n : ℕ) :
    (S ⧸ J^n) ≃ₗ[S ⧸ J^n] (Ideal.span {Ideal.Quotient.mk (J^n) E}) :=
  regularPrincipalIdealCoordinateEquiv (S ⧸ J^n) _ (wittCoordinateQuotient_relation_regular p k n)

theorem wittCoordinateQuotientRelationCoordinate_apply (n : ℕ) (a : S ⧸ J^n) :
    (wittCoordinateQuotientRelationCoordinate p k n a : S ⧸ J^n) =
      a * Ideal.Quotient.mk (J^n) E := rfl

end VasiuICM
