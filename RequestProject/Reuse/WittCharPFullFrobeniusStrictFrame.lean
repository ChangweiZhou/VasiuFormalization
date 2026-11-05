import RequestProject.Reuse.WittFullKernelFrame
noncomputable section
namespace VasiuICM
universe uA
variable (p : ℕ) [Fact p.Prime] (A : Type uA) [CommRing A] [CharP A p]
theorem wittCharPFullKernelFrobenius_mem :
    ∀ z : (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)), (WittVector.frobenius (p := p) (R := A)) (z : (WittVector p A)) ∈ (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) := by
  intro z
  change ((WittVector.frobenius (p := p) (R := A)) (z : (WittVector p A))).coeff 0 = 0
  rw [WittVector.coeff_frobenius_charP]
  have hz : (z : (WittVector p A)).coeff 0 = 0 := z.property
  rw [hz, zero_pow (Fact.out : p.Prime).ne_zero]

def wittCharPFullKernelFrobenius :
    (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) → (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) := by
  intro z
  exact ⟨(WittVector.frobenius (p := p) (R := A)) (z : (WittVector p A)), wittCharPFullKernelFrobenius_mem p A z⟩

theorem wittCharPFullKernelFrobenius_coe :
    ∀ z : (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)), (wittCharPFullKernelFrobenius p A z : (WittVector p A)) = (WittVector.frobenius (p := p) (R := A)) (z : (WittVector p A)) := by
  intro z
  rfl

theorem wittCharPFullKernelFrobenius_divided :
    ∀ z : (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)), (wittKernelDividedFrobenius p A) (wittCharPFullKernelFrobenius p A z) = (WittVector.frobenius (p := p) (R := A)) ((wittKernelDividedFrobenius p A) z) := by
  intro z
  apply WittVector.verschiebung_injective
  rw [wittKernelDividedFrobenius_verschiebung, wittCharPFullKernelFrobenius_coe,
    WittVector.verschiebung_frobenius]
  conv_lhs => rw [← wittKernelDividedFrobenius_verschiebung p A z]
  exact WittVector.frobenius_verschiebung _

end VasiuICM
