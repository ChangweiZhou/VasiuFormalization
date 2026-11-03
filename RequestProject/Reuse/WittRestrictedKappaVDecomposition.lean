import RequestProject.Reuse.WittRestrictedQuotientReadbacks

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "S" => MvPowerSeries (Fin 2) W
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local notation "B" => wittFinTwoRestrictedSubring p k
local notation "I" => RingHom.ker (wittRestrictedConstantCoeff p k)

theorem wittRestricted_kappa_V_decomposition (hp : 3 ≤ p) (w : B) :
    ∃ a : S, ∃ x : B, w = wittFinTwoRestrictedKappa p k a + wittFinTwoRestrictedVerschiebung p k hp x := by
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (wittRestrictedConstantCoeff p k w)
  let z : I := ⟨w-wittFinTwoRestrictedKappa p k a, by
    change wittRestrictedConstantCoeff p k (w-wittFinTwoRestrictedKappa p k a)=0
    rw [map_sub, wittRestrictedConstantCoeff_kappa, ha, sub_self]⟩
  refine ⟨a,wittRestrictedDividedFrobenius p k hp z, ?_⟩
  rw [wittRestrictedDividedFrobenius_verschiebung]
  change w = wittFinTwoRestrictedKappa p k a + (w-wittFinTwoRestrictedKappa p k a)
  abel

theorem wittRestricted_verschiebung_mul (hp : 3 ≤ p) (x y : B) :
    wittFinTwoRestrictedVerschiebung p k hp x * wittFinTwoRestrictedVerschiebung p k hp y =
      (p : B) * wittFinTwoRestrictedVerschiebung p k hp (x*y) := by
  apply Subtype.ext
  change WittVector.verschiebung (x : WittVector p Q) * WittVector.verschiebung (y : WittVector p Q) =
    (p : WittVector p Q) * WittVector.verschiebung ((x : WittVector p Q)*(y : WittVector p Q))
  rw [← WittVector.verschiebung_mul_frobenius, WittVector.frobenius_verschiebung]
  have he : (x : WittVector p Q)*((y : WittVector p Q)*p) =
      p • ((x : WittVector p Q)*(y : WittVector p Q)) := by rw [nsmul_eq_mul]; ring
  rw [he, map_nsmul, nsmul_eq_mul]

end VasiuICM
