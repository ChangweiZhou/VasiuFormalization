import RequestProject.Reuse.MonicIntegerEtaleInjective
import RequestProject.Reuse.IntLocalizedEtalePointUnramified
import Mathlib.RingTheory.Localization.Submodule

noncomputable section
namespace VasiuICM
open Polynomial IsLocalRing
variable (R : Type*) [CommRing R] [CharZero R]
variable (F : ℤ[X]) (hF : F.Monic) (hirr : Irreducible F) (a : R)
variable (ha : (F.map (Int.castRingHom R)).IsRoot a)
variable (hu : IsUnit ((F.map (Int.castRingHom R)).derivative.eval a))

include a ha hu in
theorem monicIntegerEtale_derivative_nonzero : AdjoinRoot.mk F F.derivative ≠ 0 := by
  have hm : monicIntegerRootMap R F a ha (AdjoinRoot.mk F F.derivative) =
      (F.map (Int.castRingHom R)).derivative.eval a := by
    simp [monicIntegerRootMap, Polynomial.derivative_map, Polynomial.eval_map]
  intro hz
  have hunit : IsUnit (monicIntegerRootMap R F a ha (AdjoinRoot.mk F F.derivative)) := hm.symm ▸ hu
  rw [hz, map_zero] at hunit
  exact not_isUnit_zero hunit

include hirr a ha hu in
theorem monicIntegerEtale_domain : IsDomain (monicIntegerEtalePair F hF).Ring := by
  letI : IsDomain (AdjoinRoot F) := AdjoinRoot.isDomain_of_prime hirr.prime
  have hd := monicIntegerEtale_derivative_nonzero R F a ha hu
  letI : IsDomain (Localization.Away (AdjoinRoot.mk F F.derivative)) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _
      (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  -- Mathlib Dec 2026: only the ring equivalence is used; its integer actions are taken by
  -- unification because of the integer-action clash on the localization.
  let e : (monicIntegerEtalePair F hF).Ring ≃+*
      Localization.Away (AdjoinRoot.mk F F.derivative) :=
    @AlgEquiv.toRingEquiv _ _ _ _ _ _ _ (_) (_) (monicIntegerEtalePair F hF).equivAwayAdjoinRoot
  exact e.toMulEquiv.isDomain _

variable [IsLocalRing R]
local instance integerEtaleDomainPrime :
    (monicIntegerEtaleResiduePrime R F hF a ha hu).IsPrime :=
  monicIntegerEtaleResiduePrime_isPrime R F hF a ha hu

include hirr in
theorem monicIntegerEtaleLocal_domain :
    IsDomain (Localization.AtPrime (monicIntegerEtaleResiduePrime R F hF a ha hu)) := by
  letI := monicIntegerEtale_domain R F hF hirr a ha hu
  infer_instance

theorem monicIntegerEtaleLocal_noetherian :
    IsNoetherianRing (Localization.AtPrime (monicIntegerEtaleResiduePrime R F hF a ha hu)) := by
  letI := monicIntegerEtalePair_etale F hF
  letI : Algebra.EssFiniteType ℤ
      (Localization.AtPrime (monicIntegerEtaleResiduePrime R F hF a ha hu)) :=
    Algebra.EssFiniteType.comp ℤ (monicIntegerEtalePair F hF).Ring _
  exact Algebra.EssFiniteType.isNoetherianRing ℤ _

include hirr in
theorem monicIntegerEtaleLocal_charZero :
    CharZero (Localization.AtPrime (monicIntegerEtaleResiduePrime R F hF a ha hu)) :=
  RingHom.charZero (monicIntegerEtaleLocalMap R F hF a ha hu)
end VasiuICM
#print axioms VasiuICM.monicIntegerEtale_derivative_nonzero
#print axioms VasiuICM.monicIntegerEtale_domain
#print axioms VasiuICM.monicIntegerEtaleLocal_domain
#print axioms VasiuICM.monicIntegerEtaleLocal_noetherian
#print axioms VasiuICM.monicIntegerEtaleLocal_charZero
