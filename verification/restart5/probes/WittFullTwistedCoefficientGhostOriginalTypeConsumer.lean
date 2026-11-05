import RequestProject.Reuse.WittFullTwistedCoefficientGhost
noncomputable section
namespace VasiuICM
namespace WittFullTwistedCoefficientGhostOriginalConsumer
universe uA
variable (p : ℕ) [Fact p.Prime] (A : Type uA) [CommRing A]
theorem wittFullTwistedCoefficientPower_constant_originalType :
    ∀ n : ℕ, (WittVector.constantCoeff : (WittVector p A) →+* A).comp (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) n) = WittVector.ghostComponent n := by
  exact VasiuICM.wittFullTwistedCoefficientPower_constant p A

theorem wittFullTwistedCoefficientPower_constant_charP_originalType :
    [CharP A p] → ∀ (n : ℕ) (x : (WittVector p A)), (WittVector.constantCoeff : (WittVector p A) →+* A) ((twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) n) x) = x.coeff 0 ^ (p^n) := by
  exact VasiuICM.wittFullTwistedCoefficientPower_constant_charP p A

theorem wittFull_p_mem_constantKernel_originalType :
    [CharP A p] → (p : (WittVector p A)) ∈ (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) := by
  exact VasiuICM.wittFull_p_mem_constantKernel p A

theorem wittFull_constantKernel_sup_p_originalType :
    [CharP A p] → (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) ⊔ Ideal.span ({(p : (WittVector p A))} : Set (WittVector p A)) = (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) := by
  exact VasiuICM.wittFull_constantKernel_sup_p p A

end WittFullTwistedCoefficientGhostOriginalConsumer
end VasiuICM
