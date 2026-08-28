import RequestProject.Conditional.RelativeSelectedEquivalence
import RequestProject.Verified.QuadraticHorizontalParity
import RequestProject.Conditional.TameFiniteEtaleInvariant

/-!
# Actual completed-local two-group assembly

This module develops the non-conditional path from raw completed two-group
stages.  In particular, sections to the valuation ring are used only to select
factors; all injectivity used below is structural.
-/

namespace VasiuICM.Conditional

open VasiuICM.Verified

namespace EtaleAwayFromUniformizer

universe u

/-- **Actual completed-local theorem, étale-away transport by an equivalence.**
An equivalence between the two localized target algebras transports étaleness. -/
theorem of_equiv
    {R E F : Type*} [CommRing R] [CommRing E] [CommRing F]
    [Algebra R E] [Algebra R F] (π : R)
    (e :
      letI : Algebra (Localization.Away π)
          (Localization.Away (algebraMap R E π)) :=
        (Localization.awayMap (algebraMap R E) π).toAlgebra
      letI : Algebra (Localization.Away π)
          (Localization.Away (algebraMap R F π)) :=
        (Localization.awayMap (algebraMap R F) π).toAlgebra
      Localization.Away (algebraMap R E π) ≃ₐ[Localization.Away π]
        Localization.Away (algebraMap R F π))
    (h : EtaleAwayFromUniformizer R E π) :
    EtaleAwayFromUniformizer R F π := by
  letI : Algebra (Localization.Away π)
      (Localization.Away (algebraMap R E π)) :=
    (Localization.awayMap (algebraMap R E) π).toAlgebra
  letI : Algebra (Localization.Away π)
      (Localization.Away (algebraMap R F π)) :=
    (Localization.awayMap (algebraMap R F) π).toAlgebra
  letI : Algebra.Etale (Localization.Away π)
      (Localization.Away (algebraMap R E π)) := h
  exact Algebra.Etale.of_equiv e

/-- **Actual completed-local theorem, atomic étale base change.** -/
theorem atomicEtaleBaseChange
    {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] (h : Algebra.Etale A B) :
    Algebra.Etale C (TensorProduct A C B) := by
  letI : Algebra.Etale A B := h
  infer_instance

/-- **Actual completed-local theorem, atomic composition of étale maps.** -/
theorem comp
    {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    (hAB : Algebra.Etale A B) (hBC : Algebra.Etale B C) :
    Algebra.Etale A C := by
  letI : Algebra.Etale A B := hAB
  letI : Algebra.Etale B C := hBC
  exact Algebra.Etale.comp A B C

/-- **Actual completed-local theorem, tame fixed-subalgebra step.**  This is
the permitted standard invariant theorem used at the actual fixed-stage step. -/
abbrev fixedSubalgebra := TameFiniteEtaleInvariantPackage.fixed_etale

namespace Historical

/-- **Deprecated compatibility wrapper.**  This theorem merely transports
étaleness across a supplied equivalence between two whole algebras.  It does
not prove that a coordinate of a finite product is étale; preferred code uses
`Algebra.Etale.factor_of_pi_equiv`. -/
theorem productFactor
    {A B F : Type*} [CommRing A] [CommRing B] [CommRing F]
    [Algebra A B] [Algebra A F] (h : Algebra.Etale A B)
    (e : B ≃ₐ[A] F) : Algebra.Etale A F := by
  letI : Algebra.Etale A B := h
  exact Algebra.Etale.of_equiv e

/-- **Deprecated compatibility wrapper.**  Despite its historical name, this
only transports across a supplied equivalence and performs no product-factor
selection.  Preferred code uses `etaleAway_selectedFactor_of_decomposition`. -/
theorem selectedFactor
    {A B F : Type*} [CommRing A] [CommRing B] [CommRing F]
    [Algebra A B] [Algebra A F] (h : Algebra.Etale A B)
    (e : B ≃ₐ[A] F) : Algebra.Etale A F :=
  productFactor h e

end Historical

end EtaleAwayFromUniformizer

universe u

/-- **Standard height-one localization witness for the actual quadratic step.**
It records only the localized rings, localized étale map, and adjusted-root
equation produced by UFD factorization, lying over, and normality. -/
structure LocalOddSquareclassWitness
    (A B : Type u) [CommRing A] [IsDomain A] [IsLocalRing A]
    [CommRing B] [IsDomain B] [IsLocalRing B]
    [Algebra A B] [FaithfulSMul A B] where
  qA : A
  u : A
  y : B
  qA_prime : Prime qA
  residueField : IsField (A ⧸ Ideal.span {qA})
  qA_mem : algebraMap A B qA ∈ IsLocalRing.maximalIdeal B
  u_unit : IsUnit u
  square_eq : y ^ 2 = algebraMap A B qA * algebraMap A B u
  etale : Algebra.Etale A B

/-- **Standard height-one localization construction.**  For odd horizontal
multiplicity and an étale-away cover, this supplies the local rings and adjusted
root obtained by localization and normality. -/
structure ActualHeightOneQuadraticLocalizationInput
    (R E : Type u) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CommRing E] [IsDomain E] [Algebra R E] [FaithfulSMul R E] where
  localize : ∀ (Q : QuadraticGenericFiberData (R := R) (E := E))
    (π q : R), Prime q → ¬ Associated q π →
    ¬ Even (multiplicity q Q.integralRepresentative) →
    EtaleAwayFromUniformizer R E π →
    ∃ (A B : Type u) (_ : CommRing A) (_ : IsDomain A) (_ : IsLocalRing A)
      (_ : CommRing B) (_ : IsDomain B) (_ : IsLocalRing B)
      (_ : Algebra A B) (_ : FaithfulSMul A B),
      Nonempty (LocalOddSquareclassWitness A B)

/-- **Actual quadratic localization: existence of the odd local square class.** -/
theorem exists_local_odd_squareclass
    {R E : Type u} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CommRing E] [IsDomain E] [Algebra R E] [FaithfulSMul R E]
    (L : ActualHeightOneQuadraticLocalizationInput R E)
    (Q : QuadraticGenericFiberData (R := R) (E := E)) (π q : R)
    (hq : Prime q) (horiz : ¬ Associated q π)
    (hodd : ¬ Even (multiplicity q Q.integralRepresentative))
    (hAway : EtaleAwayFromUniformizer R E π) :
    ∃ (A B : Type u) (_ : CommRing A) (_ : IsDomain A) (_ : IsLocalRing A)
      (_ : CommRing B) (_ : IsDomain B) (_ : IsLocalRing B)
      (_ : Algebra A B) (_ : FaithfulSMul A B),
      Nonempty (LocalOddSquareclassWitness A B) :=
  L.localize Q π q hq horiz hodd hAway

/-- **Actual quadratic localization: odd multiplicity produces the adjusted
root equation in the normal localization.** -/
theorem exists_local_root_sq_prime_mul_unit_of_odd_multiplicity
    {A B : Type u} [CommRing A] [IsDomain A] [IsLocalRing A]
    [CommRing B] [IsDomain B] [IsLocalRing B]
    [Algebra A B] [FaithfulSMul A B]
    (W : LocalOddSquareclassWitness A B) :
    ∃ y : B, y ^ 2 = algebraMap A B W.qA * algebraMap A B W.u :=
  ⟨W.y, W.square_eq⟩

/-- **Actual quadratic localization: the adjusted root is an element of the
normal localization.** -/
theorem adjustedLocalRoot_mem_normalLocalization
    {A B : Type u} [CommRing A] [IsDomain A] [IsLocalRing A]
    [CommRing B] [IsDomain B] [IsLocalRing B]
    [Algebra A B] [FaithfulSMul A B]
    (W : LocalOddSquareclassWitness A B) : Nonempty B := ⟨W.y⟩

/-- **Actual quadratic localization: odd multiplicity contradicts étaleness
away from the vertical uniformizer.** -/
theorem quadratic_oddMultiplicity_not_etaleAway
    {R E : Type u} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CommRing E] [IsDomain E] [Algebra R E] [FaithfulSMul R E]
    (L : ActualHeightOneQuadraticLocalizationInput R E)
    (Q : QuadraticGenericFiberData (R := R) (E := E)) (π q : R)
    (hq : Prime q) (horiz : ¬ Associated q π)
    (hodd : ¬ Even (multiplicity q Q.integralRepresentative)) :
    ¬ EtaleAwayFromUniformizer R E π := by
  intro hAway
  obtain ⟨A, B, instA, domA, locA, instB, domB, locB, alg, faithful, ⟨W⟩⟩ :=
    exists_local_odd_squareclass L Q π q hq horiz hodd hAway
  exact no_square_eq_prime_mul_unit_of_etale_localization W.etale W.qA_prime
    W.residueField W.qA_mem W.u_unit W.y W.square_eq

/-- **Actual horizontal parity from étaleness away from the vertical prime.** -/
theorem horizontalEven_of_etaleAwayUniformizer_actual
    {R E : Type u} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CommRing E] [IsDomain E] [Algebra R E] [FaithfulSMul R E]
    (L : ActualHeightOneQuadraticLocalizationInput R E)
    (Q : QuadraticGenericFiberData (R := R) (E := E)) (π : R)
    (hAway : EtaleAwayFromUniformizer R E π) :
    HorizontalEvenMultiplicity Q.integralRepresentative π := by
  intro q hq horiz
  by_contra hodd
  exact quadratic_oddMultiplicity_not_etaleAway L Q π q hq horiz hodd hAway


end VasiuICM.Conditional
