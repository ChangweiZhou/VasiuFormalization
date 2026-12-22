import RequestProject.Reuse.NilpotentKernelFactorization
import RequestProject.Reuse.WittCharPRestrictedRelativeKernel
noncomputable section
namespace VasiuICM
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
theorem wittCharPNilpotentQuotient_ideal_le_residue :
    (RingHom.ker g)^n ≤ RingHom.ker ρB :=
  (Ideal.pow_le_self (Nat.ne_zero_of_lt hn)).trans
    (wittCharPTestMap_kernel_le_residue B l C m ρB ρC g s hgs)

def wittCharPNilpotentQuotientResidue : (B ⧸ (RingHom.ker g)^n) →+* l :=
  residueQuotientMap B l ρB ((RingHom.ker g)^n)
    (wittCharPNilpotentQuotient_ideal_le_residue B l C m ρB ρC g s hgs n hn)

include hB in
theorem wittCharPNilpotentQuotientResidue_surjective :
    Function.Surjective (wittCharPNilpotentQuotientResidue B l C m ρB ρC g s hgs n hn) :=
  residueQuotientMap_surjective B l ρB ((RingHom.ker g)^n)
    (wittCharPNilpotentQuotient_ideal_le_residue B l C m ρB ρC g s hgs n hn) hB

include hM in
theorem wittCharPNilpotentQuotientResidue_kernel_pow :
    (RingHom.ker (wittCharPNilpotentQuotientResidue B l C m ρB ρC g s hgs n hn))^M = ⊥ :=
  residueQuotientMap_kernel_pow B l ρB ((RingHom.ker g)^n)
    (wittCharPNilpotentQuotient_ideal_le_residue B l C m ρB ρC g s hgs n hn) M hM

include hgs hn in
omit [Fact p.Prime] [PerfectRing l p] [CharP C p] [CharP m p] [PerfectRing m p] in
theorem wittCharPNilpotentQuotient_charP : CharP (B ⧸ (RingHom.ker g)^n) p := by
  refine ⟨fun x => ?_⟩
  constructor
  · intro hx
    apply (CharP.cast_eq_zero_iff l p x).mp
    have he := congrArg (wittCharPNilpotentQuotientResidue B l C m ρB ρC g s hgs n hn) hx
    simpa only [map_natCast, map_zero] using! he
  · intro hx
    have he := congrArg (nilpotentKernelQuotient B C g n) ((CharP.cast_eq_zero_iff B p x).mpr hx)
    simpa only [map_natCast, map_zero] using! he

theorem wittCharPNilpotentQuotient_residue_square :
    (wittCharPNilpotentQuotientResidue B l C m ρB ρC g s hgs n hn).comp
      (nilpotentKernelQuotient B C g n) = (RingHom.id l).comp ρB := by
  ext x
  rfl

theorem wittCharPNilpotentFactor_residue_square :
    ρC.comp (nilpotentKernelFactor B C g n hn) =
      s.comp (wittCharPNilpotentQuotientResidue B l C m ρB ρC g s hgs n hn) := by
  apply RingHom.ext
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact DFunLike.congr_fun hgs y
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPNilpotentQuotient_ideal_le_residue
#print axioms VasiuICM.wittCharPNilpotentQuotient_ideal_le_residue
#check @VasiuICM.wittCharPNilpotentQuotientResidue
#print axioms VasiuICM.wittCharPNilpotentQuotientResidue
#check @VasiuICM.wittCharPNilpotentQuotientResidue_surjective
#print axioms VasiuICM.wittCharPNilpotentQuotientResidue_surjective
#check @VasiuICM.wittCharPNilpotentQuotientResidue_kernel_pow
#print axioms VasiuICM.wittCharPNilpotentQuotientResidue_kernel_pow
#check @VasiuICM.wittCharPNilpotentQuotient_charP
#print axioms VasiuICM.wittCharPNilpotentQuotient_charP
#check @VasiuICM.wittCharPNilpotentQuotient_residue_square
#print axioms VasiuICM.wittCharPNilpotentQuotient_residue_square
#check @VasiuICM.wittCharPNilpotentFactor_residue_square
#print axioms VasiuICM.wittCharPNilpotentFactor_residue_square
