import RequestProject.Reuse.WittFullToFiniteRestrictedMap
import RequestProject.Reuse.WittSectionRestrictedLiftWitness
import RequestProject.Reuse.IdealPowerQuotientImageNilpotent

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance fullToFiniteSurjectiveLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q

theorem wittFullToFiniteRestrictedMap_surjective (n : ℕ) (hn : 1≤n) :
    Function.Surjective (wittFullToFiniteRestrictedMap p k n hn) := by
  intro w
  have hw := (wittFiniteTargetRestrictedSubring_mem p k n hn w).mp w.property
  simp only [wittFiniteTargetSection, wittIdealPowerSection, RingHom.comp_apply] at hw
  have donor := wittSectionRestricted_lift_witness p Q _ k
    (Ideal.Quotient.mk (m^n)) Ideal.Quotient.mk_surjective m n
    (idealPowerQuotient_image_pow_zero Q m n)
    (wittLinearQuotientResidue p k) (wittFiniteTarget_residue_kernel_base p k)
    (wittFullCoefficientSection p k) (w : WittVector p (Q ⧸ m^n))
  have h := donor hw
  obtain ⟨u,hu,he⟩ := h
  refine ⟨⟨u,hu⟩,?_⟩
  apply Subtype.ext
  exact he
end VasiuICM
