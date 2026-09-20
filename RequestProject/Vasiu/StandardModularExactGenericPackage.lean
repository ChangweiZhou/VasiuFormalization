import RequestProject.Vasiu.StandardModularAdjointGenericObject
import RequestProject.Vasiu.StandardModularExactGenericIndices

/-!
# The fixed modular generic package at the exact production indices

Informal source references.

* `Va3_src/Va3_2003.tex`, §3.2.7(2) (the adjoint replacement
  `(G₁,X₁,H₁) ↦ (G₁^{ad},X₁^{ad},H₁^{ad})`) and §3.2.7(3) (the toric-part
  replacement `(G₁,X₁,H₁) ↦ (G₁ × 𝔾ₘ, X₁ × {pt}, H₁ × H^{tor})`).
* `Va3_src/Va3_2003.tex`, Lemma 6.2.3 and
  `Vasiu_integral_models_streamlined.tex`, §8.1, which consume the three
  generic objects and the two finite morphisms between them.

`StandardModularExactGenericIndices` freezes the three exact indices consumed by
the modular `M1` path and proves that they are pairwise distinct although their
reflex fields and reflex primes agree.  `StandardModularExactGenericObjects` and
`StandardModularAdjointGenericObject` construct the three actual generic Shimura
schemes at those indices.  This module packages exactly those objects and
exactly the morphisms between them that the transfer consumes — nothing else:

* `ModularGenericPackage` — the **smallest fixed modular generic package**: the
  Hodge-cover, adjoint and toric-target generic Shimura schemes over the modular
  arithmetic generic base, together with their arithmetic structure morphisms,
  the toric-target-to-cover morphism (an isomorphism) and the cover-to-adjoint
  morphism (integral, and **not** an isomorphism).
* `exactModularGenericPackage` — the actual package at the exact production
  levels, for `p ≥ 5`.  Its toric comparison is an isomorphism by the class-set
  theorem `ℚ^× \ 𝔸_f^× / H^{tor} = {1}`
  (`StandardModularExactGenericObjects.targetToCoverHom_isIso`), not by any
  identification of indices; its cover-to-adjoint morphism is the actual
  degree-two quotient by the deck involution, which is proved *not* to be an
  isomorphism.
* `targetToAdjoint` and its properties — the composite finite morphism from the
  toric target to the adjoint object, again not an isomorphism.
* `no_common_carrier_for_cover_and_adjoint` — **no** generic object can serve as
  both the cover and the adjoint object compatibly with the actual quotient
  morphism.  This is the precise sense in which the index-blind assignment
  audited in `StandardModularHeckeBoundaryLevelAudit` cannot represent the
  adjoint replacement.

Why this is a *package* and not a `ModelGeometryBoundary`.  A
`ModelGeometryBoundary` must produce a generic morphism for **every** finite map
of Shimura quadruples, i.e. for every ordered pair of data; for the modular
production that would in particular require a morphism from the adjoint object
back to the Hodge cover, which has no mathematical counterpart (the covering is
a proper quotient, `coverToAdjointHom_not_isIso`).  Rather than manufacture such
values, the transfer-relevant data are specialized here to the three indices
that are actually consumed.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 2000000

namespace VasiuICM
namespace StandardModularExactGenericPackage

open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics
open StandardModularExactGenericObjects StandardModularAdjointGenericObject
open StandardModularDeckInvolution

variable (p : ℕ) (hp : p.Prime)

/-! ## The package -/

/-- **The smallest fixed modular generic package.**

It carries exactly the three actual generic Shimura schemes at the exact
production indices of `StandardModularExactGenericIndices`, their arithmetic
structure morphisms (inside the `GenericShimuraVariety` records), and the two
actual finite morphisms among them:

* the toric-target-to-cover morphism of Va3 §3.2.7(3), required to be an
  isomorphism — the scheme-level form of the toric class-set computation;
* the cover-to-adjoint morphism of Va3 §3.2.7(2), required to be integral and
  required **not** to be an isomorphism, so that no instance of this package can
  degenerate to the index-blind identification. -/
structure ModularGenericPackage where
  /-- The actual Hodge-cover generic Shimura scheme at the exact cover level. -/
  coverObject : GenericShimuraVariety (boundary.reflexField (.adjoint)) (basePrime p hp)
  /-- The actual adjoint generic Shimura scheme at the exact image level. -/
  adjointObject : GenericShimuraVariety (boundary.reflexField (.adjoint)) (basePrime p hp)
  /-- The actual toric-target generic Shimura scheme at the exact product
  level. -/
  targetObject : GenericShimuraVariety (boundary.reflexField (.adjoint)) (basePrime p hp)
  /-- The cover object carries the healthy-regular class of the arithmetic
  base. -/
  coverObject_testClass : coverObject.testClass =
    ICMGeometry.HealthyRegularTestClass.smoothTestClass (basePrime p hp).localRing
  /-- The adjoint object carries the healthy-regular class of the arithmetic
  base. -/
  adjointObject_testClass : adjointObject.testClass =
    ICMGeometry.HealthyRegularTestClass.smoothTestClass (basePrime p hp).localRing
  /-- The toric-target object carries the healthy-regular class of the
  arithmetic base. -/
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
  /-- **[Va3, 3.2.7(2)]** the actual cover-to-adjoint morphism. -/
  coverToAdjoint : coverObject.carrier ⟶ adjointObject.carrier
  /-- It is a morphism over the modular arithmetic generic base. -/
  coverToAdjoint_over : coverToAdjoint ≫ adjointObject.structureMorphism =
    coverObject.structureMorphism
  /-- It is integral, as Va3 §2.4 pro-finiteness requires of a finite Shimura
  morphism. -/
  coverToAdjoint_integral : IsIntegralHom coverToAdjoint
  /-- It is **not** an isomorphism: the adjoint object is a proper quotient of
  the Hodge cover, so no instance of this package identifies the two indices. -/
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
object**, which is the map Va3 Lemma 6.2.3 obtains by composing the toric-part
replacement with the adjoint replacement. -/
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

/-! ## The actual package at the exact production levels -/

variable (hp5 : 5 ≤ p)

/-- The cover-to-adjoint morphism is integral: the fine level-three coordinate
ring is a finite, hence integral, module over its ring of deck invariants. -/
theorem coverToAdjointHom_isIntegralHom : IsIntegralHom coverToAdjointHom := by
  apply IsIntegralHom.SpecMap_iff.mpr
  intro x
  exact Algebra.IsIntegral.isIntegral (R := adjointSubalgebra) x

/-- **The actual modular generic package at the exact production indices**, for
`p ≥ 5`.

* cover: the fine level-three modular scheme `Spec R` at the exact `GL₂` level
  `GL₂(ℤ_p)K^p(3)`;
* adjoint: `Spec R^σ`, the deck-invariant quotient, at the exact `PGL₂` image
  level;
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
