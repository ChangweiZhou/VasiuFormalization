import RequestProject.Reuse.FinTwoLinearQuotientReadbacks
import RequestProject.Reuse.AdicCompletionQuotientMaps
import RequestProject.Reuse.WittNormalizedRamification

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
variable (B : Type*) [CommRing B] [IsLocalRing B]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "Q" => S ⧸ Ideal.span {((p : S) - MvPowerSeries.X 0)}

theorem finTwoQuotient_ramification
    (e : Q ≃+* B) (y : B)
    (h0 : e (Ideal.Quotient.mk _ (MvPowerSeries.X (0 : Fin 2))) = (p : B))
    (h1 : e (Ideal.Quotient.mk _ (MvPowerSeries.X (1 : Fin 2))) = y)
    (hp : (p : B) ∈ IsLocalRing.maximalIdeal B)
    (hy : y ∈ IsLocalRing.maximalIdeal B)
    (hn : (p : B) ∉ IsLocalRing.maximalIdeal B ^ (p - 1)) :
    let m : Ideal Q := (IsLocalRing.maximalIdeal B).comap e.toRingHom
    (∀ i : Fin 2, Ideal.Quotient.mk _ (MvPowerSeries.X i) ∈ m) ∧
      (p : Q) ∉ (m ^ (p - 1) : Ideal Q) := by
  dsimp only
  constructor
  · intro i
    change e (Ideal.Quotient.mk _ (MvPowerSeries.X i)) ∈ IsLocalRing.maximalIdeal B
    fin_cases i
    · exact Eq.mpr (congrArg (fun z : B => z ∈ IsLocalRing.maximalIdeal B) h0) hp
    · exact Eq.mpr (congrArg (fun z : B => z ∈ IsLocalRing.maximalIdeal B) h1) hy
  · intro h
    have ht := idealPower_le_comap_of_le
      ((IsLocalRing.maximalIdeal B).comap e.toRingHom) (IsLocalRing.maximalIdeal B)
      e.toRingHom le_rfl (p - 1) h
    apply hn
    simpa only [Ideal.mem_comap, RingEquiv.coe_toRingHom, map_natCast] using! ht

end VasiuICM
