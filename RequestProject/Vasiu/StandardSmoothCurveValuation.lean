import RequestProject.Vasiu.QuasiFiniteDimension
import RequestProject.Reuse.AnthropicSmoothLocalNormal

/-! Rebuilt probe; actual standard-smooth curve localizations. -/
namespace VasiuICM.RationalExtension
universe u

theorem valuationRing_of_standardSmoothCurve_localization
    (K S : Type u) [Field K] [CommRing S] [Algebra K S]
    [Algebra.IsStandardSmoothOfRelativeDimension 1 K S]
    (p : Ideal S) [p.IsPrime]
    (T : Type u) [CommRing T] [Algebra S T] [IsLocalization.AtPrime T p] :
    ∃ hdom : IsDomain T, @ValuationRing T _ hdom := by
  classical
  letI : Algebra.IsStandardSmooth K S :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1
  obtain ⟨hdom, hnormal⟩ :=
    Algebra.Smooth.isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime K S p T
  letI : IsDomain T := hdom
  letI : IsIntegrallyClosed T := hnormal
  letI : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing K S
  letI : IsNoetherianRing T :=
    IsLocalization.isNoetherianRing p.primeCompl T inferInstance
  letI : IsLocalRing T := IsLocalization.AtPrime.isLocalRing T p
  obtain ⟨g, hg⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial 1 K S
  let P := MvPolynomial (Fin 1) K
  letI : Algebra P S := g.toRingHom.toAlgebra
  letI : Algebra.Etale P S := hg
  letI : Algebra P T := ((algebraMap S T).comp (algebraMap P S)).toAlgebra
  letI : IsScalarTower P S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e : P ≃ₐ[K] Polynomial K :=
    (MvPolynomial.renameEquiv K (Equiv.ofUnique (Fin 1) PUnit.{1})).trans
      (MvPolynomial.uniqueAlgEquiv K PUnit.{1})
  letI : IsPrincipalIdealRing P :=
    IsPrincipalIdealRing.of_surjective e.symm.toRingHom e.symm.surjective
  letI : Algebra.QuasiFinite P T :=
    Algebra.QuasiFinite.of_isLocalization p.primeCompl
  exact ⟨hdom, valuationRing_of_quasiFinite_of_normal P T⟩

end VasiuICM.RationalExtension

#print axioms VasiuICM.RationalExtension.valuationRing_of_standardSmoothCurve_localization
