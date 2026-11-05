import RequestProject.Reuse.NilpotentKernelFactorization
set_option pp.universes true
noncomputable section
namespace NilpotentKernelFactorizationConsumer
open VasiuICM
universe uB uC
variable (B : Type uB) (C : Type uC) [CommRing B] [CommRing C]
  (g : B →+* C) (n : ℕ) (hn : 1 ≤ n)
def consume_nilpotentKernelQuotient : B →+* (B ⧸ (RingHom.ker g)^n) :=
  VasiuICM.nilpotentKernelQuotient B C g n

def consume_nilpotentKernelFactor : (B ⧸ (RingHom.ker g)^n) →+* C :=
  VasiuICM.nilpotentKernelFactor B C g n hn

theorem consume_nilpotentKernelFactor_comp :
    (nilpotentKernelFactor B C g n hn).comp (nilpotentKernelQuotient B C g n) = g :=
  VasiuICM.nilpotentKernelFactor_comp B C g n hn

theorem consume_nilpotentKernelQuotient_surjective :
    Function.Surjective (nilpotentKernelQuotient B C g n) :=
  VasiuICM.nilpotentKernelQuotient_surjective B C g n

theorem consume_nilpotentKernelQuotient_kernel :
    RingHom.ker (nilpotentKernelQuotient B C g n) = (RingHom.ker g)^n :=
  VasiuICM.nilpotentKernelQuotient_kernel B C g n

include hn in
theorem consume_nilpotentKernelQuotient_kernel_square_zero (h : (RingHom.ker g)^(n+1) = ⊥) :
    (RingHom.ker (nilpotentKernelQuotient B C g n))^2 = ⊥ :=
  VasiuICM.nilpotentKernelQuotient_kernel_square_zero B C g n hn h

theorem consume_nilpotentKernelFactor_kernel :
    RingHom.ker (nilpotentKernelFactor B C g n hn) =
      Ideal.map (nilpotentKernelQuotient B C g n) (RingHom.ker g) :=
  VasiuICM.nilpotentKernelFactor_kernel B C g n hn

theorem consume_nilpotentKernelFactor_kernel_pow :
    (RingHom.ker (nilpotentKernelFactor B C g n hn))^n = ⊥ :=
  VasiuICM.nilpotentKernelFactor_kernel_pow B C g n hn

end NilpotentKernelFactorizationConsumer
