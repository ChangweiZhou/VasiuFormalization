import RequestProject.Vasiu.StandardModularDeckLiftIntegralComparison
import RequestProject.Conditional.GenericFibreQuotientComparison

/-!
# The generic adjoint object is the quotient of the Hodge cover by the deck
involution

Informal source references.

* `Va3_src/Va3_2003.tex`, §3.2.7(2): the adjoint replacement; the residual
  order-two symmetry is the deck involution `σ : B ↦ B + C, C ↦ -C` of the
  fine level-three cover.
* `Va3_src/Va3_2003.tex`, §3.4.5: a quotient by a finite group and its
  universal property.

## What is proved here

The concrete side of the generic identification used for Va3 6.2.3's field
`G`.

* `isQuotientBy_of_isFiniteLevelQuotient` — an order-two finite-level quotient
  is a quotient by its generator, in the sense of
  `QuotientComparison.IsQuotientBy` (universal property against **all** scheme
  targets).
* `isQuotientBy_deckSchemeAut_coverToAdjointHom` — the already formalized
  degree-two cover-to-adjoint morphism
  `StandardModularAdjointGenericObject.coverToAdjointHom` is the quotient of
  the Hodge-cover generic Shimura scheme by the deck involution
  `deckSchemeAut`.
* `isQuotientBy_deckTargetAction_targetToAdjoint` — the same statement,
  transported along the class-set isomorphism, for the toric-target generic
  Shimura scheme and the composite `targetToAdjoint` of the actual modular
  generic package.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 3200000

namespace VasiuICM
namespace StandardModularDeckGenericQuotient

open AlgebraicGeometry CategoryTheory
open QuotientComparison
open StandardModularAdjointGenericObject StandardModularDeckTargetAction
open StandardModularIntegralDeckQuotient StandardModularExactGenericPackage
open StandardModularDeckLiftIntegralComparison
open StandardModularIntegralLevelThree hiding b c base_relation coordinate_relation
  b_isUnit c_isUnit

/-! ## 1. Order-two finite-level quotients are quotients by their generator -/

/-- **An order-two finite-level quotient is a quotient by the generator.**

The universal property of `FiniteLevel.IsFiniteLevelQuotient` for the full
group `⊤` of the order-two group is exactly the universal property of the
quotient by the automorphism attached to the nontrivial element: the only other
group element acts as the identity. -/
theorem isQuotientBy_of_isFiniteLevelQuotient {S M Q : Scheme.{0}} {f : M ⟶ S}
    {rho : FiniteLevel.HeckeAction (Multiplicative (ZMod 2)) f} {pi : M ⟶ Q}
    (h : FiniteLevel.IsFiniteLevelQuotient rho ⊤ pi) :
    IsQuotientBy (rho (Multiplicative.ofAdd (1 : ZMod 2))).toHom pi := by
  intro Z k hk
  refine h.universal k ?_
  intro gamma _
  have hcases : ∀ g : Multiplicative (ZMod 2), g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := by
    decide
  rcases hcases gamma with hg | hg
  · rw [hg, map_one, FiniteLevel.AutOver.toHom_one, Category.id_comp]
  · rw [hg]
    exact hk

/-! ## 2. The concrete cover-to-adjoint morphism is the deck quotient -/

/-- The order-two deck action of the affine machinery sends the generator to
`Spec` of the integral deck involution. -/
theorem deckSpecAction_generator_toHom (R : Type) [CommRing R] :
    (deckSpecAction R (Multiplicative.ofAdd (1 : ZMod 2))).toHom =
      Spec.map (CommRingCat.ofHom (StandardModularIntegralDeckInvolution.sigmaRingHom R)) := by
  rw [show (Multiplicative.ofAdd (1 : ZMod 2)) = deckGen from rfl,
    VasiuICM.FiniteGroupQuotient.specAction_toHom]
  congr 1

/-- **The generic-fibre order-two deck quotient is a quotient by the deck
automorphism of the cover scheme.** -/
theorem isQuotientBy_deckQuotientProj_rat :
    IsQuotientBy deckSchemeAut (deckQuotientProj ℚ) := by
  have h := isQuotientBy_of_isFiniteLevelQuotient isFiniteLevelQuotient_deckQuotientProj_rat
  rwa [deckSpecAction_generator_toHom ℚ, specMap_integral_sigma_rat] at h

/-- **The actual cover-to-adjoint morphism of [Va3, §3.2.7(2)] is the quotient
of the Hodge-cover generic Shimura scheme by the deck involution**, with the
universal property against all scheme targets. -/
theorem isQuotientBy_deckSchemeAut_coverToAdjointHom :
    IsQuotientBy deckSchemeAut coverToAdjointHom :=
  (isQuotientBy_deckQuotientProj_rat.comp_iso genericFibreAdjointIso).congr_hom
    deckQuotientProj_genericFibreAdjointIso

/-! ## 3. The same statement on the toric target -/

variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

/-- **The composite toric-target-to-adjoint morphism of the actual modular
package is the quotient of the toric-target generic Shimura scheme by the
transported deck involution.**

This is the concrete side of the generic identification: the target generic
object receives the Hodge-cover component through the class-set isomorphism,
the adjoint object is its quotient by the order-two deck action, and the
quotient has the universal property against all scheme targets. -/
theorem isQuotientBy_deckTargetAction_targetToAdjoint :
    IsQuotientBy (deckTargetAction p hp hp5 (Multiplicative.ofAdd (1 : ZMod 2))).toHom
      (exactModularGenericPackage p hp hp5).targetToAdjoint := by
  have hq := isQuotientBy_deckSchemeAut_coverToAdjointHom.iso_comp
    (coverToTargetIso p hp hp5).symm
  have htau : (deckTargetAction p hp hp5 (Multiplicative.ofAdd (1 : ZMod 2))).toHom =
      (coverToTargetIso p hp hp5).symm.hom ≫ deckSchemeAut ≫
        (coverToTargetIso p hp hp5).symm.inv := by
    rw [deckTargetAction, Va3GenericComponentComparison.transportAction_toHom,
      deckCoverAction_generator, deckCoverAut_toHom]
    rfl
  have hmap : (coverToTargetIso p hp hp5).symm.hom ≫ coverToAdjointHom =
      (exactModularGenericPackage p hp hp5).targetToAdjoint := rfl
  rw [htau]
  exact hq.congr_hom hmap

end StandardModularDeckGenericQuotient
end VasiuICM
