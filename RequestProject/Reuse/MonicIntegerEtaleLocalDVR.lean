import RequestProject.Reuse.MonicIntegerEtaleLocalDomain
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

noncomputable section
namespace VasiuICM
open Polynomial IsLocalRing
variable (R : Type*) [CommRing R] [CharZero R] [IsLocalRing R]
variable (F : ℤ[X]) (hF : F.Monic) (hirr : Irreducible F) (a : R)
variable (ha : (F.map (Int.castRingHom R)).IsRoot a)
variable (hu : IsUnit ((F.map (Int.castRingHom R)).derivative.eval a))
local instance integerEtaleDVRPrime :
    (monicIntegerEtaleResiduePrime R F hF a ha hu).IsPrime :=
  monicIntegerEtaleResiduePrime_isPrime R F hF a ha hu
local notation "T" => Localization.AtPrime (monicIntegerEtaleResiduePrime R F hF a ha hu)

include hirr in
theorem monicIntegerEtaleLocal_dvr (p : ℕ) (hp : p.Prime) [CharP (ResidueField R) p] :
    letI := monicIntegerEtaleLocal_domain R F hF hirr a ha hu
    IsDiscreteValuationRing T := by
  letI := monicIntegerEtaleLocal_domain R F hF hirr a ha hu
  letI := monicIntegerEtaleLocal_noetherian R F hF a ha hu
  letI := monicIntegerEtaleLocal_charZero R F hF hirr a ha hu
  have hm := intLocalizedEtalePoint_maximalIdeal R F hF a ha hu p hp
  have hnot : ¬IsField T := by
    intro hfield
    have hz : Ideal.span {(p : T)} = ⊥ :=
      hm.symm.trans ((IsLocalRing.isField_iff_maximalIdeal_eq).mp hfield)
    have hpzero : (p : T) = 0 := Ideal.span_singleton_eq_bot.mp hz
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) hpzero
  have hprincipal : (maximalIdeal T).IsPrincipal := by
    rw [hm]
    infer_instance
  exact ((IsDiscreteValuationRing.TFAE T hnot).out 5 1).mp hprincipal
end VasiuICM
#print axioms VasiuICM.monicIntegerEtaleLocal_dvr
