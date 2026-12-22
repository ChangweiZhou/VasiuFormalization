import RequestProject.Reuse.WittFullToFiniteRestrictedSurjective
import RequestProject.Reuse.WittRestrictedInverseVerschiebung

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance finiteZeroLiftLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q

theorem wittFiniteTarget_zeroConstant_lift (n : ℕ) (hn : 1≤n)
    (w : WittVector p (Q ⧸ m^n)) (hw : w ∈ wittFiniteTargetRestrictedSubring p k n hn)
    (h0 : w.coeff 0 = 0) :
    ∃ u : WittVector p Q, u ∈ wittFinTwoRestrictedSubring p k ∧
      u.coeff 0 = 0 ∧ WittVector.map (Ideal.Quotient.mk (m^n)) u = w := by
  obtain ⟨u,hu⟩ := wittFullToFiniteRestrictedMap_surjective p k n hn ⟨w,hw⟩
  have he := congrArg (fun z : wittFiniteTargetRestrictedSubring p k n hn =>
    (z : WittVector p (Q ⧸ m^n))) hu
  change WittVector.map (Ideal.Quotient.mk (m^n)) (u : WittVector p Q) = w at he
  have hc : Ideal.Quotient.mk (m^n) ((u : WittVector p Q).coeff 0) = 0 := by
    have h := congrArg (fun z : WittVector p (Q ⧸ m^n) => z.coeff 0) he
    simpa only [WittVector.map_coeff,h0] using! h
  have hcm : (u : WittVector p Q).coeff 0 ∈ m :=
    (Ideal.pow_le_self (Nat.ne_of_gt hn)) ((Ideal.Quotient.eq_zero_iff_mem).mp hc)
  have ht : WittVector.teichmuller p ((u : WittVector p Q).coeff 0) ∈ wittFinTwoRestrictedSubring p k := by
    refine ⟨0,?_⟩
    rw [map_zero,sub_zero]
    change wittIdealRestricted p Q (RingHom.ker (wittLinearQuotientResidue p k)) _
    rw [wittFiniteTarget_residue_kernel_base]
    exact wittIdealRestricted_teichmuller p Q m _ hcm
  refine ⟨(u : WittVector p Q)-WittVector.teichmuller p ((u : WittVector p Q).coeff 0),
    (wittFinTwoRestrictedSubring p k).sub_mem u.property ht,?_,?_⟩
  · change WittVector.constantCoeff ((u : WittVector p Q)-WittVector.teichmuller p ((u : WittVector p Q).coeff 0)) = 0
    rw [map_sub]
    simp only [WittVector.constantCoeff_apply,WittVector.teichmuller_coeff_zero,sub_self]
  · rw [map_sub,WittVector.map_teichmuller,hc,WittVector.teichmuller_zero,sub_zero,he]
end VasiuICM
