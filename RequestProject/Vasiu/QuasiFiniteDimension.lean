import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-! Rebuilt algebraic adapter. No geometric or stalk valuation premise is hidden:
the dimension bound is produced from quasi-finiteness over a dimension-one ring. -/
universe u v
namespace VasiuICM.RationalExtension

theorem dimensionLEOne_of_quasiFinite
    (R : Type u) (S : Type v) [CommRing R] [CommRing S] [IsDomain S]
    [Algebra R S] [Ring.DimensionLEOne R] [Algebra.QuasiFinite R S] :
    Ring.DimensionLEOne S := by
  constructor
  intro P hP hp
  letI : P.IsPrime := hp
  obtain ⟨Q, hQ, hPQ⟩ := P.exists_le_maximal hp.ne_top
  letI : Q.IsMaximal := hQ
  suffices P = Q by simpa [this] using! hQ
  by_contra hne
  have h01 : (⊥ : Ideal S).under R < P.under R := by
    refine lt_of_le_of_ne (Ideal.comap_mono bot_le) ?_
    intro h
    exact hP (Algebra.QuasiFinite.eq_of_le_of_under_eq
      (R := R) (⊥ : Ideal S) P bot_le h).symm
  have h12 : P.under R < Q.under R := by
    refine lt_of_le_of_ne (Ideal.comap_mono hPQ) ?_
    intro h
    exact hne (Algebra.QuasiFinite.eq_of_le_of_under_eq (R := R) P Q hPQ h)
  exact Ring.DimensionLEOne.not_lt_lt
    ((⊥ : Ideal S).under R) (P.under R) (Q.under R) ⟨h01, h12⟩

theorem valuationRing_of_quasiFinite_of_normal
    (R : Type u) (S : Type v) [CommRing R] [CommRing S] [IsDomain S]
    [Algebra R S] [Ring.DimensionLEOne R] [Algebra.QuasiFinite R S]
    [IsNoetherianRing S] [IsLocalRing S] [IsIntegrallyClosed S] :
    ValuationRing S := by
  letI : Ring.DimensionLEOne S := dimensionLEOne_of_quasiFinite R S
  letI : IsDedekindDomain S := { ‹IsDomain S›, ‹IsNoetherianRing S›,
    ‹Ring.DimensionLEOne S›, ‹IsIntegrallyClosed S› with }
  exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain S).out 3 2).mp
    (inferInstance : IsDedekindDomain S)

end VasiuICM.RationalExtension

#print axioms VasiuICM.RationalExtension.dimensionLEOne_of_quasiFinite
#print axioms VasiuICM.RationalExtension.valuationRing_of_quasiFinite_of_normal
