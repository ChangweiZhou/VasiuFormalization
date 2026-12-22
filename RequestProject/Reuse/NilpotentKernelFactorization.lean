import RequestProject.Reuse.NilpotentResidueQuotient
noncomputable section
namespace VasiuICM
universe uB uC
variable (B : Type uB) (C : Type uC) [CommRing B] [CommRing C]
  (g : B →+* C) (n : ℕ) (hn : 1 ≤ n)

def nilpotentKernelQuotient : B →+* (B ⧸ (RingHom.ker g)^n) :=
  Ideal.Quotient.mk ((RingHom.ker g)^n)

def nilpotentKernelFactor : (B ⧸ (RingHom.ker g)^n) →+* C :=
  residueQuotientMap B C g ((RingHom.ker g)^n) (Ideal.pow_le_self (Nat.ne_zero_of_lt hn))

theorem nilpotentKernelFactor_comp :
    (nilpotentKernelFactor B C g n hn).comp (nilpotentKernelQuotient B C g n) = g := by
  ext x
  rfl

theorem nilpotentKernelQuotient_surjective :
    Function.Surjective (nilpotentKernelQuotient B C g n) := Ideal.Quotient.mk_surjective

theorem nilpotentKernelQuotient_kernel :
    RingHom.ker (nilpotentKernelQuotient B C g n) = (RingHom.ker g)^n := Ideal.mk_ker

include hn in
theorem nilpotentKernelQuotient_kernel_square_zero (h : (RingHom.ker g)^(n+1) = ⊥) :
    (RingHom.ker (nilpotentKernelQuotient B C g n))^2 = ⊥ := by
  rw [nilpotentKernelQuotient_kernel, ← pow_mul]
  apply le_antisymm _ bot_le
  rw [← h]
  apply Ideal.pow_le_pow_right
  simpa only [Nat.mul_two] using! Nat.add_le_add_left hn n

theorem nilpotentKernelFactor_kernel :
    RingHom.ker (nilpotentKernelFactor B C g n hn) =
      Ideal.map (nilpotentKernelQuotient B C g n) (RingHom.ker g) :=
  residueQuotientMap_kernel B C g ((RingHom.ker g)^n) (Ideal.pow_le_self (Nat.ne_zero_of_lt hn))

theorem nilpotentKernelFactor_kernel_pow :
    (RingHom.ker (nilpotentKernelFactor B C g n hn))^n = ⊥ := by
  rw [nilpotentKernelFactor_kernel, ← Ideal.map_pow]
  exact Ideal.map_quotient_self _
end VasiuICM
set_option pp.universes true
#check @VasiuICM.nilpotentKernelQuotient
#print axioms VasiuICM.nilpotentKernelQuotient
#check @VasiuICM.nilpotentKernelFactor
#print axioms VasiuICM.nilpotentKernelFactor
#check @VasiuICM.nilpotentKernelFactor_comp
#print axioms VasiuICM.nilpotentKernelFactor_comp
#check @VasiuICM.nilpotentKernelQuotient_surjective
#print axioms VasiuICM.nilpotentKernelQuotient_surjective
#check @VasiuICM.nilpotentKernelQuotient_kernel
#print axioms VasiuICM.nilpotentKernelQuotient_kernel
#check @VasiuICM.nilpotentKernelQuotient_kernel_square_zero
#print axioms VasiuICM.nilpotentKernelQuotient_kernel_square_zero
#check @VasiuICM.nilpotentKernelFactor_kernel
#print axioms VasiuICM.nilpotentKernelFactor_kernel
#check @VasiuICM.nilpotentKernelFactor_kernel_pow
#print axioms VasiuICM.nilpotentKernelFactor_kernel_pow
