import RequestProject.Reuse.FinTwoLinearQuotientReadbacks

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
variable (B : Type*) [CommRing B]
local notation "W" => WittVector p k
local notation "S" => MvPowerSeries (Fin 2) W

theorem finTwoLinearQuotientComposition_readbacks
    (e : PowerSeries W ≃+* B) (ι : W →+* B) (y : B)
    (hC : ∀ a, e (PowerSeries.C a) = ι a) (hX : e PowerSeries.X = y) :
    let q := (finTwoLinearQuotientEquiv p k).trans e
    (∀ a, q (Ideal.Quotient.mk _ (MvPowerSeries.C a)) = ι a) ∧
      q (Ideal.Quotient.mk _ (MvPowerSeries.X (0 : Fin 2))) = (p : B) ∧
      q (Ideal.Quotient.mk _ (MvPowerSeries.X (1 : Fin 2))) = y := by
  dsimp only
  constructor
  · intro a
    change e (finTwoLinearQuotientEquiv p k _) = ι a
    rw [finTwoLinearQuotientEquiv_C, hC]
  constructor
  · change e (finTwoLinearQuotientEquiv p k _) = (p : B)
    rw [finTwoLinearQuotientEquiv_X_zero, map_natCast]
  · change e (finTwoLinearQuotientEquiv p k _) = y
    rw [finTwoLinearQuotientEquiv_X_one, hX]

end VasiuICM
