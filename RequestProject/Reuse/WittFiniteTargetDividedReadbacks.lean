import RequestProject.Reuse.WittFiniteTargetDividedFrobenius

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "S" => MvPowerSeries (Fin 2) W
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance finiteF1ReadbackLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q
variable (n : ℕ) (hn : 1≤n)
local notation "A" => Q ⧸ m^n
local notation "B" => wittFiniteTargetRestrictedSubring p k n hn

local notation "I" => RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)

def wittFiniteTargetVOne (hp : 3≤p) : I :=
  ⟨wittFiniteTargetVerschiebung p k n hn hp 1, by
    change (WittVector.verschiebung (1 : WittVector p A)).coeff 0 = 0
    exact WittVector.verschiebung_coeff_zero _⟩

theorem wittFiniteTargetDividedFrobenius_VOne (hp : 3≤p) :
    wittFiniteTargetDividedFrobenius p k n hn hp (wittFiniteTargetVOne p k n hn hp) = 1 := by
  apply Subtype.ext
  apply WittVector.verschiebung_injective
  exact wittKernelDividedFrobenius_verschiebung p A
    (wittFiniteTargetKernelToFull p k n hn (wittFiniteTargetVOne p k n hn hp))

theorem wittFiniteTargetDividedFrobenius_span_range (hp : 3≤p) :
    Submodule.span B (Set.range (wittFiniteTargetDividedFrobenius p k n hn hp)) = ⊤ := by
  apply top_unique
  intro a ha
  have h1 : (1:B) ∈ Submodule.span B (Set.range (wittFiniteTargetDividedFrobenius p k n hn hp)) :=
    Submodule.subset_span ⟨wittFiniteTargetVOne p k n hn hp, wittFiniteTargetDividedFrobenius_VOne p k n hn hp⟩
  simpa only [smul_eq_mul,mul_one] using!
    (Submodule.span B (Set.range (wittFiniteTargetDividedFrobenius p k n hn hp))).smul_mem a h1

theorem wittFiniteTargetDividedFrobenius_relation (hp : 3≤p) (z : I) :
    wittFiniteTargetFrobenius p k n hn (z:B) = (p:B)*wittFiniteTargetDividedFrobenius p k n hn hp z := by
  have he := congrArg (wittFiniteTargetFrobenius p k n hn)
    (wittFiniteTargetDividedFrobenius_verschiebung p k n hn hp z)
  rw [wittFiniteTarget_frobenius_verschiebung] at he
  exact he.symm.trans (mul_comm _ _)
end VasiuICM
