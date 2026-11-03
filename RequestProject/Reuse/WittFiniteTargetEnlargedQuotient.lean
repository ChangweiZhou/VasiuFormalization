import RequestProject.Reuse.WittFiniteTargetEnlargedKernel

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance finiteEnlargedQuotientLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q
variable (n : ℕ) (hn : 1≤n) (hp : 3≤p)
local notation "Bup" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "Iup" => RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))
local notation "K" => RingHom.ker (wittFiniteTargetStepMap p k n hn)

def wittFiniteTargetEnlargedQuotientEquiv : Bup ⧸ (Iup ⊔ K) ≃+* (Q ⧸ m^n) :=
  (Ideal.quotEquivOfEq (wittFiniteTargetEnlargedIdeal_eq_kernel p k n hn hp)).trans
    (((wittFiniteTargetConstantCoeff p k n hn).comp (wittFiniteTargetStepMap p k n hn)).quotientKerEquivOfSurjective
      ((wittFiniteTargetConstantCoeff_surjective p k n hn).comp
        (wittFiniteTargetStepMap_surjective p k n hn)))

theorem wittFiniteTargetEnlargedQuotientEquiv_mk (x : Bup) :
    wittFiniteTargetEnlargedQuotientEquiv p k n hn hp (Ideal.Quotient.mk (Iup ⊔ K) x) =
      wittFiniteTargetConstantCoeff p k n hn (wittFiniteTargetStepMap p k n hn x) := by
  simp only [wittFiniteTargetEnlargedQuotientEquiv,RingEquiv.trans_apply,
    Ideal.quotEquivOfEq_mk,RingHom.quotientKerEquivOfSurjective_apply_mk,RingHom.comp_apply]
end VasiuICM
