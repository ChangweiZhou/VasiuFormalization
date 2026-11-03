import RequestProject.Reuse.WittLinearQuotientResidue

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "S" => MvPowerSeries (Fin 2) W
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}

def wittFullCoefficientSection : W →+* WittVector p Q :=
  (wittFinTwoFullWittKappa p k).comp MvPowerSeries.C

theorem wittFullCoefficientSection_map (a : W) :
    wittFullCoefficientSection p k a =
      WittVector.map ((Ideal.Quotient.mk (Ideal.span {E})).comp MvPowerSeries.C)
        (wittCoefficientCanonicalDelta p k a) := by
  change WittVector.map (Ideal.Quotient.mk (Ideal.span {E}))
    (wittFinTwoCanonicalDelta p k (MvPowerSeries.C a)) = _
  rw [← wittCoefficientDelta_naturality]
  apply WittVector.ext
  intro n
  simp only [WittVector.map_coeff, RingHom.comp_apply]

theorem wittFullCoefficientSection_splitting :
    (WittVector.map (wittLinearQuotientResidue p k)).comp
      (wittFullCoefficientSection p k) = RingHom.id W := by
  apply RingHom.ext
  intro a
  change WittVector.map (wittLinearQuotientResidue p k)
    (wittFullCoefficientSection p k a) = a
  rw [wittFullCoefficientSection_map]
  have hs := RingHom.congr_fun (wittCoefficientCanonicalDelta_splitting p k) a
  apply WittVector.ext
  intro n
  have hc := congrArg (fun w : W => w.coeff n) hs
  simpa only [RingHom.comp_apply, RingHom.id_apply, WittVector.map_coeff,
    wittLinearQuotientResidue_C] using hc

end VasiuICM
