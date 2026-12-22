import RequestProject.Vasiu.StandardModularAdjointGenericObject
import RequestProject.Vasiu.StandardModularExactGenericIndices

/-!
# Legacy sigma-invariant algebraic package at the modular index labels

Semantic correction (2026-10-29): this file packages concrete schemes and
finite algebraic morphisms. The `.adjoint` branch of
`exactModularGenericPackage` is `Spec R^σ`, with the degree-two invariant-ring
map from `Spec R`. It is NOT established as the canonical Shimura scheme or
the canonical cover-to-adjoint morphism for the original principal-three
PGL₂ datum and level.

The checked native quotient projection for that level is bijective, whereas
the actual invariant-ring map has an explicit pair of distinct complex points
with equal image. The checked commuting-comparison obstruction therefore
rules out identifying these maps through compatible complex comparisons.
It does not rule out an unrelated bare set equivalence or a bare
`CanonicalModelAlgebraicUniformization` certificate: those types do not impose
this cross-group functoriality square.

All declarations and proof bodies below are retained. In particular the
integral and non-isomorphism results remain valid for the chosen sigma
quotient. The field `coverToAdjoint_not_isIso` is a restriction of this legacy
algebraic package, not a necessary property of the original adjoint Shimura
projection. Distinct datum indices alone do not prohibit an isomorphic
comparison. The cover representability and toric class-set results are not
withdrawn. Canonical/source-faithful production of the disputed adjoint branch
must use a corrected object/map and an actual commuting comparison; no Va3
adjoint-replacement conclusion is supplied by this package.
-/

noncomputable section

-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 200000

namespace VasiuICM
namespace StandardModularExactGenericPackage

open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics
open StandardModularExactGenericObjects StandardModularAdjointGenericObject
open StandardModularDeckInvolution

variable (p : ℕ) (hp : p.Prime)

/-! ## The package -/

/-- **The retained sigma-quotient algebraic package (not a canonical adjoint package).**

It carries three chosen algebraic schemes, stored in `GenericShimuraVariety` records, at the
production indices of `StandardModularExactGenericIndices`, their arithmetic
structure morphisms (inside the `GenericShimuraVariety` records), and the two
actual finite morphisms among them:

* the chosen toric-target-to-cover morphism, required to be an
  isomorphism — the scheme-level form of the toric class-set computation;
* the chosen cover-to-invariant-quotient morphism, required to be integral and
  non-isomorphic. This is a property of this legacy package, not of the
  original principal-three adjoint Shimura projection. -/
structure ModularGenericPackage where
  /-- The actual Hodge-cover generic Shimura scheme at the exact cover level. -/
  coverObject : GenericShimuraVariety (boundary.reflexField (.adjoint)) (basePrime p hp)
  /-- The chosen `.adjoint`-labelled algebraic scheme; canonical identification
  at the original adjoint level is not supplied by this field. -/
  adjointObject : GenericShimuraVariety (boundary.reflexField (.adjoint)) (basePrime p hp)
  /-- The actual toric-target generic Shimura scheme at the exact product
  level. -/
  targetObject : GenericShimuraVariety (boundary.reflexField (.adjoint)) (basePrime p hp)
  /-- The cover record uses the explicitly specified smooth test class. -/
  coverObject_testClass : coverObject.testClass =
    ICMGeometry.HealthyRegularTestClass.smoothTestClass (basePrime p hp).localRing
  /-- The adjoint-labelled record uses the explicitly specified smooth test class. -/
  adjointObject_testClass : adjointObject.testClass =
    ICMGeometry.HealthyRegularTestClass.smoothTestClass (basePrime p hp).localRing
  /-- The target record uses the explicitly specified smooth test class. -/
  targetObject_testClass : targetObject.testClass =
    ICMGeometry.HealthyRegularTestClass.smoothTestClass (basePrime p hp).localRing
  /-- **[Va3, 3.2.7(3)]** the actual toric-target-to-cover morphism. -/
  targetToCover : targetObject.carrier ⟶ coverObject.carrier
  /-- It is a morphism over the modular arithmetic generic base. -/
  targetToCover_over : targetToCover ≫ coverObject.structureMorphism =
    targetObject.structureMorphism
  /-- It is an isomorphism: the toric factor contributes only its class set,
  which is a singleton at the exact production level. -/
  targetToCover_isIso : IsIso targetToCover
  /-- The chosen cover-to-`.adjoint` algebraic morphism; not a certified
  realization of the Va3 adjoint replacement. -/
  coverToAdjoint : coverObject.carrier ⟶ adjointObject.carrier
  /-- It is a morphism over the modular arithmetic generic base. -/
  coverToAdjoint_over : coverToAdjoint ≫ adjointObject.structureMorphism =
    coverObject.structureMorphism
  /-- Integrality of the chosen algebraic morphism. Integrality alone does not
  identify it with the source-cited Shimura morphism. -/
  coverToAdjoint_integral : IsIntegralHom coverToAdjoint
  /-- It is not an isomorphism, by this package's explicit requirement. For
  `exactModularGenericPackage` this concerns the proper sigma quotient, not
  the original principal-three adjoint projection. -/
  coverToAdjoint_not_isIso : ¬ IsIso coverToAdjoint

namespace ModularGenericPackage

variable {p hp}
variable (P : ModularGenericPackage p hp)

attribute [instance] ModularGenericPackage.targetToCover_isIso
attribute [instance] ModularGenericPackage.coverToAdjoint_integral

/-- The toric-target-to-cover isomorphism of the package. -/
def targetToCoverIso : P.targetObject.carrier ≅ P.coverObject.carrier :=
  haveI := P.targetToCover_isIso
  asIso P.targetToCover

@[simp] theorem targetToCoverIso_hom : P.targetToCoverIso.hom = P.targetToCover := rfl

/-- **The composite finite morphism from the toric target to the adjoint
object** of this algebraic package. No identification with the
source-cited Va3 composite is supplied for its sigma-quotient branch. -/
def targetToAdjoint : P.targetObject.carrier ⟶ P.adjointObject.carrier :=
  P.targetToCover ≫ P.coverToAdjoint

/-- The composite is a morphism over the modular arithmetic generic base. -/
theorem targetToAdjoint_over :
    P.targetToAdjoint ≫ P.adjointObject.structureMorphism =
      P.targetObject.structureMorphism := by
  rw [targetToAdjoint, Category.assoc, P.coverToAdjoint_over, P.targetToCover_over]

/-- The composite is integral. -/
theorem targetToAdjoint_integral : IsIntegralHom P.targetToAdjoint := by
  haveI := P.targetToCover_isIso
  haveI := P.coverToAdjoint_integral
  haveI : IsIntegralHom P.targetToCover := by
    have : IsIso P.targetToCover := P.targetToCover_isIso
    infer_instance
  exact MorphismProperty.comp_mem _ _ _ this P.coverToAdjoint_integral

/-- **The toric target is not the adjoint object either.**  If the composite
were an isomorphism, so would be the cover-to-adjoint quotient. -/
theorem targetToAdjoint_not_isIso : ¬ IsIso P.targetToAdjoint := by
  intro hiso
  haveI := P.targetToCover_isIso
  haveI := hiso
  refine P.coverToAdjoint_not_isIso ?_
  have hcov : P.coverToAdjoint = inv P.targetToCover ≫ P.targetToAdjoint := by
    rw [targetToAdjoint, IsIso.inv_hom_id_assoc]
  rw [hcov]
  infer_instance

/-- **No single generic object can play both the cover and the adjoint role.**

If a generic Shimura scheme `V` were identified with the cover object and with
the adjoint object in such a way that the actual quotient morphism of the
package is the composite of the two identifications, then that quotient morphism
would be an isomorphism, which the package forbids.  This is the exact defect of
an index-blind interpretation: it attaches one object to both indices. -/
theorem no_common_carrier_for_cover_and_adjoint
    (V : GenericShimuraVariety (boundary.reflexField (.adjoint)) (basePrime p hp))
    (eCover : V.carrier ≅ P.coverObject.carrier)
    (eAdjoint : V.carrier ≅ P.adjointObject.carrier)
    (hcompat : eCover.inv ≫ eAdjoint.hom = P.coverToAdjoint) : False := by
  refine P.coverToAdjoint_not_isIso ?_
  rw [← hcompat]
  infer_instance

/-- **The cover-to-adjoint morphism has no retraction.**  In particular the
adjoint object is not a retract of the Hodge cover; the covering is proper. -/
theorem no_retraction_coverToAdjoint
    (r : P.adjointObject.carrier ⟶ P.coverObject.carrier)
    (hr : P.coverToAdjoint ≫ r = 𝟙 _)
    (hs : r ≫ P.coverToAdjoint = 𝟙 _) : False :=
  P.coverToAdjoint_not_isIso ⟨r, hr, hs⟩

end ModularGenericPackage

/-! ## The legacy algebraic package at the recorded index labels -/

variable (hp5 : 5 ≤ p)

/-- The cover-to-adjoint morphism is integral: the fine level-three coordinate
ring is a finite, hence integral, module over its ring of deck invariants. -/
theorem coverToAdjointHom_isIntegralHom : IsIntegralHom coverToAdjointHom := by
  apply IsIntegralHom.SpecMap_iff.mpr
  intro x
  exact Algebra.IsIntegral.isIntegral (R := adjointSubalgebra) x

/-- **The legacy algebraic package assigned to the modular index labels**, for
`p ≥ 5`.

* cover: the fine level-three modular scheme `Spec R` at the exact `GL₂` level
  `GL₂(ℤ_p)K^p(3)`;
* `.adjoint` label: `Spec R^σ`, the deck-invariant quotient, NOT a certified
  canonical realization at the original PGL₂ principal-three level;
* toric target: the class-set disjoint union of copies of the cover, at the
  exact `GL₂ × 𝔾ₘ` product level;
* toric-target-to-cover: the codiagonal, an isomorphism by the class-set
  theorem;
* cover-to-adjoint: the actual degree-two quotient morphism, integral and not an
  isomorphism. -/
def exactModularGenericPackage : ModularGenericPackage p hp where
  coverObject := coverGenericObject p hp
  adjointObject := adjointGenericObject p hp
  targetObject := targetGenericObject p hp
  coverObject_testClass := rfl
  adjointObject_testClass := rfl
  targetObject_testClass := rfl
  targetToCover := targetToCoverHom p hp
  targetToCover_over := targetToCoverHom_over p hp
  targetToCover_isIso := targetToCoverHom_isIso p hp hp5
  coverToAdjoint := coverToAdjointHom
  coverToAdjoint_over := coverToAdjointHom_over p hp
  coverToAdjoint_integral := coverToAdjointHom_isIntegralHom
  coverToAdjoint_not_isIso := coverToAdjointHom_not_isIso

@[simp] theorem exactModularGenericPackage_coverObject :
    (exactModularGenericPackage p hp hp5).coverObject = coverGenericObject p hp := rfl

@[simp] theorem exactModularGenericPackage_adjointObject :
    (exactModularGenericPackage p hp hp5).adjointObject = adjointGenericObject p hp := rfl

@[simp] theorem exactModularGenericPackage_targetObject :
    (exactModularGenericPackage p hp hp5).targetObject = targetGenericObject p hp := rfl

@[simp] theorem exactModularGenericPackage_targetToCover :
    (exactModularGenericPackage p hp hp5).targetToCover = targetToCoverHom p hp := rfl

@[simp] theorem exactModularGenericPackage_coverToAdjoint :
    (exactModularGenericPackage p hp hp5).coverToAdjoint = coverToAdjointHom := rfl

/-- **The cover-to-adjoint morphism of the actual package coequalizes the deck
involution.**  This is the quotient relation at the exact production level: the
deck group is the order-two group generated by `σ`. -/
theorem exactModularGenericPackage_deck_invariant :
    deckSchemeAut ≫ (exactModularGenericPackage p hp hp5).coverToAdjoint =
      (exactModularGenericPackage p hp hp5).coverToAdjoint :=
  coverToAdjointHom_deck_invariant

/-- **The quotient universal property of the actual package at affine targets.**
Any morphism out of the Hodge cover which coequalizes the deck involution
factors uniquely through the adjoint object of the package. -/
theorem exactModularGenericPackage_universal_property (T : CommRingCat)
    (g : (exactModularGenericPackage p hp hp5).coverObject.carrier ⟶ Spec T)
    (hg : deckSchemeAut ≫ g = g) :
    ∃! g' : (exactModularGenericPackage p hp hp5).adjointObject.carrier ⟶ Spec T,
      (exactModularGenericPackage p hp hp5).coverToAdjoint ≫ g' = g :=
  adjoint_universal_property_affine T g hg

end StandardModularExactGenericPackage
end VasiuICM

#print axioms VasiuICM.StandardModularExactGenericPackage.exactModularGenericPackage

#print axioms VasiuICM.StandardModularExactGenericPackage.exactModularGenericPackage_deck_invariant

#print axioms VasiuICM.StandardModularExactGenericPackage.exactModularGenericPackage_universal_property
