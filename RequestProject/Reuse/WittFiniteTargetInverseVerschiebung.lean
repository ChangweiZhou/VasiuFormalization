import RequestProject.Reuse.WittFiniteTargetZeroConstantLift

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance finiteInverseVLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q

theorem wittFiniteTargetRestrictedSubring_shift_mem_of_coeff_zero (hp : 3≤p)
    (n : ℕ) (hn : 1≤n) (w : WittVector p (Q ⧸ m^n))
    (hw : w ∈ wittFiniteTargetRestrictedSubring p k n hn) (h0 : w.coeff 0 = 0) :
    w.shift 1 ∈ wittFiniteTargetRestrictedSubring p k n hn := by
  obtain ⟨u,hu,hu0,he⟩ := wittFiniteTarget_zeroConstant_lift p k n hn w hw h0
  have hm := wittFullToFiniteRestricted_mem p k n hn (u.shift 1)
    (wittFinTwoRestrictedSubring_shift_mem_of_coeff_zero p k hp u hu hu0)
  have hs : WittVector.map (Ideal.Quotient.mk (m^n)) (u.shift 1) = w.shift 1 := by
    apply WittVector.ext
    intro i
    have h := congrArg (fun z : WittVector p (Q ⧸ m^n) => z.coeff (1+i)) he
    simpa only [WittVector.map_coeff,WittVector.shift_coeff] using! h
  rwa [hs] at hm
end VasiuICM
