import RequestProject.Reuse.LocalizationCommSemiringCoherence
import Mathlib.RingTheory.Localization.AtPrime.Basic
noncomputable section
namespace VasiuICM
/-- Exact literal AtPrime carrier equals the carrier inferred for its existing CommRing dictionary.
Both raw expressions were extracted without unfolding the arithmetic ring. -/
theorem raw_atPrime_commRing_carrier (R : Type) [cR : CommRing R]
    (q : Ideal R) [hq : q.IsPrime] :
    let d0 := (@CommRing.toCommSemiring.{0} R cR)
    let d1 := (@Localization.AtPrime.{0} R d0 q hq)
    let d2 := (@CommSemiring.toSemiring.{0} R d0)
    let d3 := (@Semiring.toMonoidWithZero.{0} R d2)
    let d4 := (@MonoidWithZero.toMonoid.{0} R d3)
    let d5 := (@Ideal.primeCompl.{0} R d2 q hq)
    let d6 := (@CommSemiring.toCommMonoid.{0} R d0)
    let d7 := (@OreLocalization.oreSetComm.{0} R d6 d5)
    let d8 := (@CommRing.toNonUnitalCommRing.{0} R cR)
    let d9 := (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} R d8)
    let d10 := (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} R d9)
    let d11 := (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} R d10)
    let d12 := (@NonUnitalNonAssocSemiring.toAddCommMonoid.{0} R d11)
    let d13 := (@AddCommMonoid.toAddMonoid.{0} R d12)
    let d14 := (@Semiring.toModule.{0} R d2)
    let d15 := (@Module.toDistribMulAction.{0,0} R R d2 d12 d14)
    let d16 := (@DistribMulAction.toMulAction.{0,0} R R d4 d13 d15)
    let d17 := (@OreLocalization.{0,0} R d4 d5 d7 R d16)
    d1 = d17 := by
  rfl
end VasiuICM
#print axioms VasiuICM.raw_atPrime_commRing_carrier
