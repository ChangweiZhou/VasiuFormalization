import RequestProject.Reuse.WittFiniteTargetInverseVerschiebung
import RequestProject.Reuse.WittFiniteTargetOperators
import RequestProject.Reuse.WittKernelDividedFrobenius

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "S" => MvPowerSeries (Fin 2) W
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance finiteDividedLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q
variable (n : ℕ) (hn : 1≤n)
local notation "A" => Q ⧸ m^n
local notation "B" => wittFiniteTargetRestrictedSubring p k n hn

def wittFiniteTargetConstantCoeff : B →+* A :=
  (WittVector.constantCoeff : WittVector p A →+* A).comp (wittFiniteTargetRestrictedSubring p k n hn).subtype

local notation "I" => RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)

def wittFiniteTargetKernelToFull (z : I) :
    RingHom.ker (WittVector.constantCoeff : WittVector p A →+* A) :=
  ⟨((z : B) : WittVector p A), by
    simpa only [RingHom.mem_ker, wittFiniteTargetConstantCoeff, RingHom.comp_apply,
      Subring.subtype_apply] using z.property⟩

theorem wittFiniteTargetKernelTail_mem (hp : 3 ≤ p) (z : I) :
    wittKernelTail p A (wittFiniteTargetKernelToFull p k n hn z) ∈ B := by
  have h0 : (((z : B) : WittVector p A)).coeff 0 = 0 := z.property
  have h := wittFiniteTargetRestrictedSubring_shift_mem_of_coeff_zero p k hp n hn
    ((z : B) : WittVector p A) (z : B).property h0
  have he : wittKernelTail p A (wittFiniteTargetKernelToFull p k n hn z) =
      (((z : B) : WittVector p A)).shift 1 := by
    apply WittVector.ext
    intro i
    simp only [wittKernelTail,WittVector.coeff_mk,WittVector.shift_coeff,Nat.add_comm,wittFiniteTargetKernelToFull]
  rwa [he]

def wittFiniteTargetDividedFrobenius (hp : 3 ≤ p) :
    I →ₛₗ[wittFiniteTargetFrobenius p k n hn] B where
  toFun z := ⟨wittKernelTail p A (wittFiniteTargetKernelToFull p k n hn z),
    wittFiniteTargetKernelTail_mem p k n hn hp z⟩
  map_add' z w := by
    apply Subtype.ext
    exact (wittKernelDividedFrobenius p A).map_add
      (wittFiniteTargetKernelToFull p k n hn z) (wittFiniteTargetKernelToFull p k n hn w)
  map_smul' a z := by
    apply Subtype.ext
    exact (wittKernelDividedFrobenius p A).map_smulₛₗ
      (a : WittVector p A) (wittFiniteTargetKernelToFull p k n hn z)

theorem wittFiniteTargetDividedFrobenius_coe (hp : 3 ≤ p) (z : I) :
    (wittFiniteTargetDividedFrobenius p k n hn hp z : WittVector p A) =
      wittKernelDividedFrobenius p A (wittFiniteTargetKernelToFull p k n hn z) := rfl

theorem wittFiniteTargetDividedFrobenius_verschiebung (hp : 3 ≤ p) (z : I) :
    wittFiniteTargetVerschiebung p k n hn hp (wittFiniteTargetDividedFrobenius p k n hn hp z) = (z : B) := by
  apply Subtype.ext
  exact wittKernelDividedFrobenius_verschiebung p A (wittFiniteTargetKernelToFull p k n hn z)

end VasiuICM
