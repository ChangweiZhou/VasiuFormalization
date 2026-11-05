import RequestProject.Reuse.WittCharPRestrictedDividedFrobenius
import RequestProject.Reuse.WittFullKernelFrame
noncomputable section
namespace VasiuICM
universe uA uk
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
def wittCharPFullCoefficientInclusion : (wittCharPRestrictedSubring p A k ρ hρ n hn) →+* (WittVector p A) := by
  exact (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype

theorem wittCharPFullCoefficientInclusion_apply (w : (wittCharPRestrictedSubring p A k ρ hρ n hn)) : (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) w = (w : (WittVector p A)) := by
  rfl

theorem wittCharPFullCoefficient_constant : (WittVector.constantCoeff : (WittVector p A) →+* A).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) = (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn) := by
  rfl

theorem wittCharPFullCoefficient_frobenius (w : (wittCharPRestrictedSubring p A k ρ hρ n hn)) : (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) ((wittCharPRestrictedFrobenius p A k ρ hρ n hn) w) = (WittVector.frobenius (p := p) (R := A)) ((wittCharPFullCoefficientInclusion p A k ρ hρ n hn) w) := by
  exact wittCharPRestrictedFrobenius_coe p A k ρ hρ n hn w

theorem wittCharPFullCoefficient_kernel_le : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) ≤ Ideal.comap (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) := by
  intro z hz
  exact ((wittCharPRestrictedKernelToFull p A k ρ hρ n hn) ⟨z, hz⟩).property

theorem wittCharPFullCoefficient_divided (z : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) : (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) ((wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) z) = wittKernelDividedFrobenius p A ((wittCharPRestrictedKernelToFull p A k ρ hρ n hn) z) := by
  exact wittCharPRestrictedDividedFrobenius_coe p A k ρ hρ n hn z

theorem wittCharPFullCoefficient_VOne : (wittCharPRestrictedKernelToFull p A k ρ hρ n hn) (wittCharPRestrictedVElement p A k ρ hρ n hn 1) = wittFullKernelVElement p A 1 := by
  apply Subtype.ext
  rfl

end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPFullCoefficientInclusion
#print axioms VasiuICM.wittCharPFullCoefficientInclusion
#check @VasiuICM.wittCharPFullCoefficientInclusion_apply
#print axioms VasiuICM.wittCharPFullCoefficientInclusion_apply
#check @VasiuICM.wittCharPFullCoefficient_constant
#print axioms VasiuICM.wittCharPFullCoefficient_constant
#check @VasiuICM.wittCharPFullCoefficient_frobenius
#print axioms VasiuICM.wittCharPFullCoefficient_frobenius
#check @VasiuICM.wittCharPFullCoefficient_kernel_le
#print axioms VasiuICM.wittCharPFullCoefficient_kernel_le
#check @VasiuICM.wittCharPFullCoefficient_divided
#print axioms VasiuICM.wittCharPFullCoefficient_divided
#check @VasiuICM.wittCharPFullCoefficient_VOne
#print axioms VasiuICM.wittCharPFullCoefficient_VOne
