import RequestProject.Reuse.WittCharPFullFrobeniusStrictFrame
noncomputable section
namespace VasiuICM
namespace WittCharPFullFrobeniusStrictFrameOriginalConsumer
universe uA
variable (p : ℕ) [Fact p.Prime] (A : Type uA) [CommRing A] [CharP A p]
theorem wittCharPFullKernelFrobenius_mem_originalType :
    ∀ z : (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)), (WittVector.frobenius (p := p) (R := A)) (z : (WittVector p A)) ∈ (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) := by
  exact VasiuICM.wittCharPFullKernelFrobenius_mem p A

def wittCharPFullKernelFrobenius_originalType :
    (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) → (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) := by
  exact VasiuICM.wittCharPFullKernelFrobenius p A

theorem wittCharPFullKernelFrobenius_coe_originalType :
    ∀ z : (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)), (wittCharPFullKernelFrobenius p A z : (WittVector p A)) = (WittVector.frobenius (p := p) (R := A)) (z : (WittVector p A)) := by
  exact VasiuICM.wittCharPFullKernelFrobenius_coe p A

theorem wittCharPFullKernelFrobenius_divided_originalType :
    ∀ z : (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)), (wittKernelDividedFrobenius p A) (wittCharPFullKernelFrobenius p A z) = (WittVector.frobenius (p := p) (R := A)) ((wittKernelDividedFrobenius p A) z) := by
  exact VasiuICM.wittCharPFullKernelFrobenius_divided p A

end WittCharPFullFrobeniusStrictFrameOriginalConsumer
end VasiuICM
