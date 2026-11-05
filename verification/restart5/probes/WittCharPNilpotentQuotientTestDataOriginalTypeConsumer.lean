import RequestProject.Reuse.WittCharPNilpotentQuotientTestData
set_option pp.universes true
noncomputable section
namespace WittCharPNilpotentQuotientTestDataConsumer
open VasiuICM
universe uB uC ul um
variable (p : ℕ) [Fact p.Prime]
  (B : Type uB) [CommRing B] [CharP B p]
  (l : Type ul) [Field l] [CharP l p] [PerfectRing l p]
  (C : Type uC) [CommRing C] [CharP C p]
  (m : Type um) [Field m] [CharP m p] [PerfectRing m p]
  (ρB : B →+* l) (hB : Function.Surjective ρB)
  (ρC : C →+* m) (hC : Function.Surjective ρC)
  (M L : ℕ) (hM : (RingHom.ker ρB)^M = ⊥) (hL : (RingHom.ker ρC)^L = ⊥)
  (g : B →+* C) (s : l →+* m) (hgs : ρC.comp g = s.comp ρB)
  (n : ℕ) (hn : 1 ≤ n)

include hgs hn in
theorem consume_wittCharPNilpotentQuotient_ideal_le_residue :
    (RingHom.ker g)^n ≤ RingHom.ker ρB :=
  VasiuICM.wittCharPNilpotentQuotient_ideal_le_residue B l C m ρB ρC g s hgs n hn

def consume_wittCharPNilpotentQuotientResidue : (B ⧸ (RingHom.ker g)^n) →+* l :=
  VasiuICM.wittCharPNilpotentQuotientResidue B l C m ρB ρC g s hgs n hn

include hB in
theorem consume_wittCharPNilpotentQuotientResidue_surjective :
    Function.Surjective (wittCharPNilpotentQuotientResidue B l C m ρB ρC g s hgs n hn) :=
  VasiuICM.wittCharPNilpotentQuotientResidue_surjective B l C m ρB hB ρC g s hgs n hn

include hM in
theorem consume_wittCharPNilpotentQuotientResidue_kernel_pow :
    (RingHom.ker (wittCharPNilpotentQuotientResidue B l C m ρB ρC g s hgs n hn))^M = ⊥ :=
  VasiuICM.wittCharPNilpotentQuotientResidue_kernel_pow B l C m ρB ρC M hM g s hgs n hn

include hgs hn in
omit [Fact p.Prime] [PerfectRing l p] [CharP C p] [CharP m p] [PerfectRing m p] in
theorem consume_wittCharPNilpotentQuotient_charP : CharP (B ⧸ (RingHom.ker g)^n) p :=
  VasiuICM.wittCharPNilpotentQuotient_charP p B l C m ρB ρC g s hgs n hn

theorem consume_wittCharPNilpotentQuotient_residue_square :
    (wittCharPNilpotentQuotientResidue B l C m ρB ρC g s hgs n hn).comp
      (nilpotentKernelQuotient B C g n) = (RingHom.id l).comp ρB :=
  VasiuICM.wittCharPNilpotentQuotient_residue_square B l C m ρB ρC g s hgs n hn

theorem consume_wittCharPNilpotentFactor_residue_square :
    ρC.comp (nilpotentKernelFactor B C g n hn) =
      s.comp (wittCharPNilpotentQuotientResidue B l C m ρB ρC g s hgs n hn) :=
  VasiuICM.wittCharPNilpotentFactor_residue_square B l C m ρB ρC g s hgs n hn

end WittCharPNilpotentQuotientTestDataConsumer
