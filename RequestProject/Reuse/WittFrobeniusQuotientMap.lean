import RequestProject.Reuse.WittFinTwoCanonicalDelta

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local notation "σ" => wittPowerSeriesFrobenius 2 p k

def wittFinTwoFullWittKappa : S →+* WittVector p Q :=
  (WittVector.map (Ideal.Quotient.mk (Ideal.span {E}))).comp (wittFinTwoCanonicalDelta p k)

theorem wittFinTwoFullWittKappa_coeff_zero (a : S) :
    (wittFinTwoFullWittKappa p k a).coeff 0 = Ideal.Quotient.mk (Ideal.span {E}) a := by
  change (WittVector.map (Ideal.Quotient.mk (Ideal.span {E}))
    (wittFinTwoCanonicalDelta p k a)).coeff 0 = _
  rw [WittVector.map_coeff, wittFinTwoCanonicalDelta_coeff_zero]

theorem wittFinTwoFullWittKappa_frobenius (a : S) :
    WittVector.frobenius (wittFinTwoFullWittKappa p k a) =
      wittFinTwoFullWittKappa p k (σ a) := by
  change WittVector.frobenius (WittVector.map (Ideal.Quotient.mk (Ideal.span {E}))
    (wittFinTwoCanonicalDelta p k a)) = _
  rw [← (WittVector.frobenius_isPoly p).map,
    wittFinTwoCanonicalDelta_frobenius]
  rfl

theorem wittFinTwoFullWittKappa_ideal (a : S) (ha : a ∈ Ideal.span {E}) :
    (wittFinTwoFullWittKappa p k a).coeff 0 = 0 := by
  rw [wittFinTwoFullWittKappa_coeff_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ha

end VasiuICM
