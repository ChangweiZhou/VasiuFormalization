import RequestProject.Reuse.WittLinearQuotientResidueKernel

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "S" => MvPowerSeries (Fin 2) W
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local notation "π" => Ideal.Quotient.mk (Ideal.span {E})
local notation "J" => Ideal.span ({(p : Q), π (MvPowerSeries.X (1 : Fin 2))} : Set Q)

theorem wittLinearQuotientResidue_surjective : Function.Surjective (wittLinearQuotientResidue p k) := by
  intro a
  refine ⟨π (MvPowerSeries.C (WittVector.teichmuller p a)), ?_⟩
  rw [wittLinearQuotientResidue_C]
  simp

theorem wittLinearQuotientResidue_ideal_isMaximal : (J).IsMaximal := by
  rw [← wittLinearQuotientResidue_kernel]
  exact RingHom.ker_isMaximal_of_surjective (wittLinearQuotientResidue p k)
    (wittLinearQuotientResidue_surjective p k)

end VasiuICM
