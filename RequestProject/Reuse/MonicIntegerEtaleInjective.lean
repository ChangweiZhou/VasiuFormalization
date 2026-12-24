import RequestProject.Reuse.MonicIntegerRootInjective
import RequestProject.Reuse.MonicIntegerEtaleAwayReadback
import RequestProject.Reuse.LocalizationInjectiveNumerators
import RequestProject.Reuse.MonicIntegerEtaleLocalMap

noncomputable section
namespace VasiuICM
open Polynomial IsLocalRing
variable (R : Type*) [CommRing R] [CharZero R]
variable (F : ℤ[X]) (hF : F.Monic) (hirr : Irreducible F) (a : R)
variable (ha : (F.map (Int.castRingHom R)).IsRoot a)
variable (hu : IsUnit ((F.map (Int.castRingHom R)).derivative.eval a))

include hirr in
theorem monicIntegerEtaleRootMap_injective :
    Function.Injective (monicIntegerEtaleRootMap R F hF a ha hu) := by
  -- Mathlib Dec 2026: only the ring equivalence is used; its integer actions are taken by
  -- unification because of the integer-action clash on the localization.
  let e : (monicIntegerEtalePair F hF).Ring ≃+*
      Localization.Away (AdjoinRoot.mk F F.derivative) :=
    (@AlgEquiv.toRingEquiv _ _ _ _ _ _ _ (_) (_) (monicIntegerEtalePair F hF).equivAwayAdjoinRoot)
  let g : Localization.Away (AdjoinRoot.mk F F.derivative) →+* R :=
    (monicIntegerEtaleRootMap R F hF a ha hu).toRingHom.comp e.symm.toRingHom
  have hg : Function.Injective g := by
    apply localizationMap_injective_of_numerators (Submonoid.powers (AdjoinRoot.mk F F.derivative))
    change Function.Injective (((monicIntegerEtaleRootMap R F hF a ha hu).toRingHom.comp
      (@AlgEquiv.toRingEquiv _ _ _ _ _ _ _ (_) (_) (monicIntegerEtalePair F hF).equivAwayAdjoinRoot).symm.toRingHom).comp _)
    rw [monicIntegerEtaleRootMap_away_numerators]
    exact monicIntegerRootMap_injective R F hF hirr a ha
  intro x y h
  apply e.injective
  apply hg
  change monicIntegerEtaleRootMap R F hF a ha hu (e.symm (e x)) =
    monicIntegerEtaleRootMap R F hF a ha hu (e.symm (e y))
  simpa only [RingEquiv.symm_apply_apply] using! h

variable [IsLocalRing R]
local instance integerEtaleInjectionPrime :
    (monicIntegerEtaleResiduePrime R F hF a ha hu).IsPrime :=
  monicIntegerEtaleResiduePrime_isPrime R F hF a ha hu

include hirr in
theorem monicIntegerEtaleLocalMap_injective :
    Function.Injective (monicIntegerEtaleLocalMap R F hF a ha hu) := by
  apply localizationMap_injective_of_numerators
    (monicIntegerEtaleResiduePrime R F hF a ha hu).primeCompl
  have hc : (monicIntegerEtaleLocalMap R F hF a ha hu).comp
      (algebraMap (monicIntegerEtalePair F hF).Ring
        (Localization.AtPrime (monicIntegerEtaleResiduePrime R F hF a ha hu))) =
      (monicIntegerEtaleRootMap R F hF a ha hu).toRingHom :=
    RingHom.ext (monicIntegerEtaleLocalMap_algebraMap R F hF a ha hu)
  rw [hc]
  exact monicIntegerEtaleRootMap_injective R F hF hirr a ha hu
end VasiuICM
#print axioms VasiuICM.monicIntegerEtaleRootMap_injective
#print axioms VasiuICM.monicIntegerEtaleLocalMap_injective
