import RequestProject.Reuse.WittRestrictedInverseVerschiebung
import RequestProject.Reuse.WittKernelDividedFrobenius

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "S" => MvPowerSeries (Fin 2) W
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local notation "B" => wittFinTwoRestrictedSubring p k

def wittRestrictedConstantCoeff : B →+* Q :=
  (WittVector.constantCoeff : WittVector p Q →+* Q).comp (wittFinTwoRestrictedSubring p k).subtype

local notation "I" => RingHom.ker (wittRestrictedConstantCoeff p k)

def wittRestrictedKernelToFull (z : I) :
    RingHom.ker (WittVector.constantCoeff : WittVector p Q →+* Q) :=
  ⟨((z : B) : WittVector p Q), by
    simpa only [RingHom.mem_ker, wittRestrictedConstantCoeff, RingHom.comp_apply,
      Subring.subtype_apply] using z.property⟩

theorem wittRestrictedKernelTail_mem (hp : 3 ≤ p) (z : I) :
    wittKernelTail p Q (wittRestrictedKernelToFull p k z) ∈ B := by
  apply wittFinTwoRestrictedSubring_verschiebung_reflect p k hp
  rw [wittKernelTail_verschiebung]
  exact (z : B).property

def wittRestrictedDividedFrobenius (hp : 3 ≤ p) :
    I →ₛₗ[wittFinTwoRestrictedFrobenius p k] B where
  toFun z := ⟨wittKernelTail p Q (wittRestrictedKernelToFull p k z),
    wittRestrictedKernelTail_mem p k hp z⟩
  map_add' z w := by
    apply Subtype.ext
    exact (wittKernelDividedFrobenius p Q).map_add
      (wittRestrictedKernelToFull p k z) (wittRestrictedKernelToFull p k w)
  map_smul' a z := by
    apply Subtype.ext
    exact (wittKernelDividedFrobenius p Q).map_smulₛₗ
      (a : WittVector p Q) (wittRestrictedKernelToFull p k z)

theorem wittRestrictedDividedFrobenius_coe (hp : 3 ≤ p) (z : I) :
    (wittRestrictedDividedFrobenius p k hp z : WittVector p Q) =
      wittKernelDividedFrobenius p Q (wittRestrictedKernelToFull p k z) := rfl

theorem wittRestrictedDividedFrobenius_verschiebung (hp : 3 ≤ p) (z : I) :
    wittFinTwoRestrictedVerschiebung p k hp (wittRestrictedDividedFrobenius p k hp z) = (z : B) := by
  apply Subtype.ext
  exact wittKernelDividedFrobenius_verschiebung p Q (wittRestrictedKernelToFull p k z)

end VasiuICM
