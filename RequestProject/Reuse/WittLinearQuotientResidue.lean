import RequestProject.Reuse.WittFrobeniusQuotientMap
import RequestProject.Reuse.WittCoefficientDeltaNaturality

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "S" => MvPowerSeries (Fin 2) W
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}

def wittLinearQuotientResidue : Q →+* k :=
  Ideal.Quotient.lift (Ideal.span {E})
    ((WittVector.constantCoeff : W →+* k).comp MvPowerSeries.constantCoeff) (by
      change Ideal.span {E} ≤ RingHom.ker ((WittVector.constantCoeff : W →+* k).comp MvPowerSeries.constantCoeff)
      apply Ideal.span_le.mpr
      intro a ha
      rcases Set.mem_singleton_iff.mp ha with rfl
      change WittVector.constantCoeff (MvPowerSeries.constantCoeff E) = 0
      simp)

theorem wittLinearQuotientResidue_mk (a : S) :
    wittLinearQuotientResidue p k (Ideal.Quotient.mk (Ideal.span {E}) a) =
      WittVector.constantCoeff (MvPowerSeries.constantCoeff a) := rfl

theorem wittLinearQuotientResidue_C (a : W) :
    wittLinearQuotientResidue p k
      (Ideal.Quotient.mk (Ideal.span {E}) (MvPowerSeries.C a)) =
        WittVector.constantCoeff a := by
  rw [wittLinearQuotientResidue_mk, MvPowerSeries.constantCoeff_C]

end VasiuICM
