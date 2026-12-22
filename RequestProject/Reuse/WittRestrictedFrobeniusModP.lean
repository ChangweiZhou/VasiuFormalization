import RequestProject.Reuse.WittRestrictedKappaVDecomposition
import RequestProject.Reuse.FrobeniusModPrimeSquareDecomposition

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "S" => MvPowerSeries (Fin 2) W
local notation "B" => wittFinTwoRestrictedSubring p k

theorem wittRestricted_frobenius_mod_p (hp : 3 ≤ p) (w : B) :
    wittFinTwoRestrictedFrobenius p k w - w^p ∈ Ideal.span {(p : B)} := by
  have hd := wittRestricted_kappa_V_decomposition p k hp w
  obtain ⟨a,x,rfl⟩ := hd
  apply frobenius_mod_prime_of_square_decomposition p B (wittFinTwoRestrictedFrobenius p k)
  · obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (wittFinTwoFrobenius_mod_p p k a)
    apply Ideal.mem_span_singleton.mpr
    refine ⟨wittFinTwoRestrictedKappa p k b, ?_⟩
    rw [wittFinTwoRestrictedKappa_frobenius]
    have he := congrArg (wittFinTwoRestrictedKappa p k) hb
    simpa only [map_sub,map_pow,map_mul,map_natCast] using! he
  · rw [wittFinTwoRestricted_frobenius_verschiebung, mul_comm]
    exact Ideal.mem_span_singleton.mpr ⟨x,rfl⟩
  · rw [pow_two,wittRestricted_verschiebung_mul]
    exact Ideal.mem_span_singleton.mpr ⟨wittFinTwoRestrictedVerschiebung p k hp (x*x),rfl⟩

end VasiuICM
