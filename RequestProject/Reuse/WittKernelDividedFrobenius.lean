import Mathlib.RingTheory.WittVector.Identities

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
local notation "I" => RingHom.ker (WittVector.constantCoeff : WittVector p A →+* A)

def wittKernelTail (z : I) : WittVector p A := WittVector.mk p (fun n => (z : WittVector p A).coeff (n+1))

theorem wittKernelTail_verschiebung (z : I) :
    WittVector.verschiebung (wittKernelTail p A z) = z := by
  apply WittVector.ext
  intro n
  cases n with
  | zero =>
    rw [WittVector.verschiebung_coeff_zero]
    exact z.property.symm
  | succ n => rw [WittVector.verschiebung_coeff_succ]; rfl

def wittKernelDividedFrobenius : I →ₛₗ[WittVector.frobenius (p := p) (R := A)] WittVector p A where
  toFun := wittKernelTail p A
  map_add' z w := by
    apply WittVector.verschiebung_injective
    rw [map_add, wittKernelTail_verschiebung, wittKernelTail_verschiebung,
      wittKernelTail_verschiebung]
    rfl
  map_smul' a z := by
    apply WittVector.verschiebung_injective
    rw [wittKernelTail_verschiebung]
    change a * (z : WittVector p A) = WittVector.verschiebung
      (WittVector.frobenius a * wittKernelTail p A z)
    rw [mul_comm (WittVector.frobenius a), WittVector.verschiebung_mul_frobenius,
      wittKernelTail_verschiebung, mul_comm]

theorem wittKernelDividedFrobenius_verschiebung (z : I) :
    WittVector.verschiebung (wittKernelDividedFrobenius p A z) = z :=
  wittKernelTail_verschiebung p A z

end VasiuICM
