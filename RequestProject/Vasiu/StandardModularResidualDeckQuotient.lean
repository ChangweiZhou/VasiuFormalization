import RequestProject.Vasiu.StandardModularIntegralDeckTorsor
import RequestProject.Vasiu.StandardModularIntegralDeckGenericAction
import RequestProject.Concrete.FpqcFiniteEtaleTransition

/-!
# The actual fixed-ring quotient with its generic comparison

The residual order-two torsor supplies the full quotient universal property
against all scheme targets. This file carries it to the same fixed-ring
carrier and projection used by the checked generic-base-change theorems.
The quotient structure map is derived and identified with the actual base
algebra map. At ℤ_(p), the canonical generic comparison is then constructed.

The group here is the actual finite residual deck group. Assignment to the
adelic level H₀⁺, its relation to K(3), and transport to the production reflex
prime remain separate tasks. No finite-level extension property is assumed.
-/

noncomputable section
namespace VasiuICM.StandardModularResidualDeckQuotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open StandardModularIntegralLevelThree StandardModularIntegralAdjointQuotient
open StandardModularIntegralDeckQuotient StandardModularIntegralAdjointBaseChange
open StandardModularIntegralDeckBaseChange

attribute [local instance] StandardModularIntegralDeckQuotient.affineSelfDistribMulAction
attribute [local instance] StandardModularIntegralAdjointQuotient.affineSelfModule

variable (R : Type) [CommRing R]

/-- The actual finite-group invariant quotient and the actual equalizer
quotient have the same fixed coordinate algebra. -/
def invariantQuotientIsoFixed :
    deckQuotientScheme R ≅ Spec (CommRingCat.of (adjointSubalgebra R)) :=
  FiniteGroupQuotient.specRingEquivIso
    (Subalgebra.equivOfEq (adjointSubalgebra R)
      (FiniteGroupQuotient.invariantSubalgebra R (CoordinateRing R) DeckGroup)
      (invariantSubalgebra_eq_adjoint R).symm).toRingEquiv

/-- The comparison isomorphism preserves the actual quotient projection. -/
theorem deckQuotientProj_invariantQuotientIsoFixed :
    deckQuotientProj R ≫ (invariantQuotientIsoFixed R).hom = quotientProjection R := by
  rw [deckQuotientProj, FiniteGroupQuotient.quotientProj, invariantQuotientIsoFixed,
    FiniteGroupQuotient.specRingEquivIso_hom, quotientProjection, ← Spec.map_comp,
    FiniteGroupQuotient.quotientRingHom]
  congr 1 <;> ext a <;> rfl

/-- The fixed-ring projection is the quotient by the actual residual group,
with the universal property against arbitrary scheme targets. -/
theorem fixedProjection_isFiniteLevelQuotient (h2 : IsUnit (2 : R))
    [Nontrivial (CoordinateRing R)] :
    FiniteLevel.IsFiniteLevelQuotient (residualSpecAction R) ⊤ (quotientProjection R) := by
  have h := (isFiniteLevelQuotient_deckQuotientProj R h2).comp_iso
    (invariantQuotientIsoFixed R)
  rw [deckQuotientProj_invariantQuotientIsoFixed] at h
  exact h

/-- The existing finite-level quotient record, built on the actual fixed ring. -/
def fixedQuotient (h2 : IsUnit (2 : R)) [Nontrivial (CoordinateRing R)] :
    FiniteLevel.FiniteLevelQuotient (residualSpecAction R) ⊤ where
  Q := Spec (CommRingCat.of (adjointSubalgebra R))
  proj := quotientProjection R
  isQuotient := fixedProjection_isFiniteLevelQuotient R h2

/-- The structure morphism derived by the quotient universal property is
the actual fixed-algebra structure morphism. -/
theorem fixedQuotient_structMor (h2 : IsUnit (2 : R)) [Nontrivial (CoordinateRing R)] :
    (fixedQuotient R h2).structMor = quotientStructure R :=
  (fixedQuotient R h2).isQuotient.hom_ext
    ((fixedQuotient R h2).proj_structMor.trans (quotientProjection_structure R).symm)

/-- The actual integral arithmetic cover is nontrivial because it maps to
the nontrivial rational coordinate ring. -/
theorem arithmeticCoordinateRing_nontrivial (p : ℕ) (hp : p.Prime) :
    Nontrivial (CoordinateRing (IntLocalizedAt p hp)) := by
  letI : Nontrivial (CoordinateRing ℚ) :=
    StandardModularFineLevelThreeScheme.coordinateRing_nontrivial
  exact (coordMap (IntLocalizedAt p hp) ℚ).domain_nontrivial

/-- The actual residual quotient over ℤ_(p), with no quotient-property input. -/
def arithmeticFixedQuotient (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    FiniteLevel.FiniteLevelQuotient (residualSpecAction (IntLocalizedAt p hp)) ⊤ := by
  letI := arithmeticCoordinateRing_nontrivial p hp
  exact fixedQuotient (IntLocalizedAt p hp) (isUnit_two_intLocalizedAt p hp hp5)

/-- The actual quotient record has the rational fixed-ring quotient as its
canonical generic fibre, compatibly with the generic base structure map. -/
theorem arithmeticFixedQuotient_genericComparison (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ e : pullback (arithmeticFixedQuotient p hp hp5).structMor
        (baseMap (IntLocalizedAt p hp) (FractionRing (IntLocalizedAt p hp))) ≅
          Spec (CommRingCat.of (adjointSubalgebra ℚ)),
      e.hom ≫ rationalQuotientCanonicalStructure p hp = pullback.snd _ _ := by
  letI := arithmeticCoordinateRing_nontrivial p hp
  have heq : (arithmeticFixedQuotient p hp hp5).structMor =
      quotientStructure (IntLocalizedAt p hp) :=
    fixedQuotient_structMor (IntLocalizedAt p hp) (isUnit_two_intLocalizedAt p hp hp5)
  rw [heq]
  exact ⟨modularQuotientCanonicalGenericFibreIso p hp hp5,
    modularQuotientCanonicalGenericFibreIso_over p hp hp5⟩

end VasiuICM.StandardModularResidualDeckQuotient

#print axioms VasiuICM.StandardModularResidualDeckQuotient.fixedProjection_isFiniteLevelQuotient
#print axioms VasiuICM.StandardModularResidualDeckQuotient.arithmeticFixedQuotient
#print axioms VasiuICM.StandardModularResidualDeckQuotient.arithmeticFixedQuotient_genericComparison
