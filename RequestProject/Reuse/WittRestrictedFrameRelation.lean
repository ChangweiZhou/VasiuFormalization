import RequestProject.Reuse.WittRestrictedDividedFrobenius

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "B" => wittFinTwoRestrictedSubring p k
local notation "I" => RingHom.ker (wittRestrictedConstantCoeff p k)

theorem wittRestrictedDividedFrobenius_relation (hp : 3 ≤ p) (z : I) :
    wittFinTwoRestrictedFrobenius p k (z : B) =
      (p:B) * wittRestrictedDividedFrobenius p k hp z := by
  have he := congrArg (wittFinTwoRestrictedFrobenius p k)
    (wittRestrictedDividedFrobenius_verschiebung p k hp z)
  rw [wittFinTwoRestricted_frobenius_verschiebung] at he
  exact he.symm.trans (mul_comm _ _)

end VasiuICM
