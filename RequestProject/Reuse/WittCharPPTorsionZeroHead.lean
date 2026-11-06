import RequestProject.Reuse.WittKernelDividedFrobenius
noncomputable section
namespace VasiuICM
universe uA
variable (p : ℕ) [Fact p.Prime] (A : Type uA) [CommRing A] [CharP A p]
theorem wittCharP_pTorsion_mul_zeroHead (a b : WittVector p A)
    (ha : (p : WittVector p A) * a = 0)
    (hb : (WittVector.constantCoeff : WittVector p A →+* A) b = 0) :
    a * b = 0 := by
  have hF : WittVector.frobenius a = 0 := by
    apply WittVector.verschiebung_injective
    rw [WittVector.verschiebung_frobenius, map_zero, mul_comm a (p : WittVector p A), ha]
  let z : RingHom.ker (WittVector.constantCoeff : WittVector p A →+* A) := ⟨b,hb⟩
  calc
    a * b = WittVector.verschiebung (wittKernelDividedFrobenius p A z) * a := by
      rw [wittKernelDividedFrobenius_verschiebung]
      exact mul_comm a b
    _ = WittVector.verschiebung (wittKernelDividedFrobenius p A z * WittVector.frobenius a) :=
      (WittVector.verschiebung_mul_frobenius _ _).symm
    _ = 0 := by rw [hF, mul_zero, map_zero]
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharP_pTorsion_mul_zeroHead
#print axioms VasiuICM.wittCharP_pTorsion_mul_zeroHead
