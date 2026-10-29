import RequestProject.Vasiu.ModularCurveLiteralBoundary
import RequestProject.Vasiu.StandardModularFineLevelThreeScheme

/-! Exact native arithmetic generic carrier extracted from the old generic
scheme file, without period uniformization or legacy transfer consumers.
This provides no canonical-model/EP theorem. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.StandardModularVa3ComparisonBase
/-- **The fraction-field extension of an injective map of a domain into a
field.**  Stated for an arbitrary domain so that the tautological localization
structure of `FractionRing O` is the one used; the conclusion is a bare ring
homomorphism and therefore transports to any carrier. -/
def fractionRingLift {O : Type} [CommRing O] [IsDomain O] {K : Type} [Field K]
    (g : O →+* K) (hg : Function.Injective g) : FractionRing O →+* K :=
  IsFractionRing.lift hg

/-- A homomorphism of fields is injective, so the fraction-field extension is
an embedding of `Frac(O)` into `K`. -/
theorem fractionRingLift_injective {O : Type} [CommRing O] [IsDomain O]
    {K : Type} [Field K] (g : O →+* K) (hg : Function.Injective g) :
    Function.Injective (fractionRingLift g hg) :=
  (fractionRingLift g hg).injective

end VasiuICM.StandardModularVa3ComparisonBase

namespace VasiuICM.StandardModularLevelThreeGenericScheme
open ModularCurveLiteralSemantics StandardModularVa3ComparisonBase
open StandardModularIntegralComponentBase
variable (p : ℕ)

/-- The modular reflex-prime local ring embeds into `ℚ`. -/
def localRingToRat (hp' : p.Prime) : (basePrime p hp').localRing →+* ℚ :=
  (intLocalizedAtToRat p hp').comp (modularBasePrimeRingEquiv p hp').toRingHom

theorem localRingToRat_injective (hp' : p.Prime) :
    Function.Injective (localRingToRat p hp') :=
  (intLocalizedAt_algebraMap_injective p hp').comp
    (modularBasePrimeRingEquiv p hp').injective

/-- The fraction field of the modular reflex-prime local ring maps to `ℚ`. -/
def genericBaseToRat (hp' : p.Prime) :
    FractionRing ((basePrime p hp').localRing) →+* ℚ :=
  fractionRingLift (localRingToRat p hp') (localRingToRat_injective p hp')

/-- Hence `Spec ℚ` is a scheme over Va3's generic base at the modular reflex
prime. -/
def ratToGenericBase (hp' : p.Prime) :
    Spec (CommRingCat.of ℚ) ⟶ ICMGeometry.genericBase ((basePrime p hp').localRing) :=
  Spec.map (CommRingCat.ofHom (genericBaseToRat p hp'))

/-- **The fixed level-three scheme, over the arithmetic generic base of Va3
6.2.3 at the modular reflex prime.**  This is the structure morphism a
`GenericShimuraVariety` at that prime must carry. -/
def fixedGenericStructureMorphism (hp' : p.Prime) :
    StandardModularFineLevelThreeScheme.scheme.left ⟶
      ICMGeometry.genericBase ((basePrime p hp').localRing) :=
  StandardModularFineLevelThreeScheme.scheme.hom ≫ ratToGenericBase p hp'

/-- **The fixed modular generic scheme.**

A `GenericShimuraVariety` at the fixed modular reflex prime whose carrier is
the fixed fine level-three scheme and whose structure morphism is the fixed
one above.  The single argument is the healthy-regular test class of the
arithmetic base — data about `Spec O_(v)` alone — so no scheme, and no
Shimura-variety-valued function, is chosen by the caller. -/
def fixedGenericShimuraVariety (hp' : p.Prime)
    (T : ICMGeometry.HealthyRegularTestClass ((basePrime p hp').localRing)) :
    GenericShimuraVariety (boundary.reflexField (.adjoint)) (basePrime p hp') where
  testClass := T
  carrier := StandardModularFineLevelThreeScheme.scheme.left
  structureMorphism := fixedGenericStructureMorphism p hp'

@[simp]
theorem fixedGenericShimuraVariety_carrier (hp' : p.Prime)
    (T : ICMGeometry.HealthyRegularTestClass ((basePrime p hp').localRing)) :
    (fixedGenericShimuraVariety p hp' T).carrier =
      StandardModularFineLevelThreeScheme.scheme.left := rfl

@[simp]
theorem fixedGenericShimuraVariety_structureMorphism (hp' : p.Prime)
    (T : ICMGeometry.HealthyRegularTestClass ((basePrime p hp').localRing)) :
    (fixedGenericShimuraVariety p hp' T).structureMorphism =
      fixedGenericStructureMorphism p hp' := rfl

end VasiuICM.StandardModularLevelThreeGenericScheme

#print axioms VasiuICM.StandardModularVa3ComparisonBase.fractionRingLift
#print axioms VasiuICM.StandardModularLevelThreeGenericScheme.genericBaseToRat
#print axioms VasiuICM.StandardModularLevelThreeGenericScheme.fixedGenericShimuraVariety
#print axioms VasiuICM.StandardModularLevelThreeGenericScheme.fixedGenericShimuraVariety_structureMorphism
