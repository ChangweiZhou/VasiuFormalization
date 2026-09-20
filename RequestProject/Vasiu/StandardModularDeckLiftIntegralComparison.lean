import RequestProject.Vasiu.StandardModularIntegralDeckQuotient
import RequestProject.Vasiu.StandardModularDeckLiftTargetAction

/-!
# The deck lift acts by the integral deck involution, and the generic quotient

Informal source references.

* `Va3_src/Va3_2003.tex`, §3.2.3(1)–(2): the prime-to-`p` Hecke action and the
  finite-level quotients.
* `Va3_src/Va3_2003.tex`, §3.2.7(2): the degree-two cover-to-adjoint quotient.

This module closes the loop between the three constructions of this round:

* `specMap_integral_sigma_rat` — the generic fibre of the **integral** deck
  involution `B ↦ B + C`, `C ↦ -C` of
  `StandardModularIntegralDeckInvolution` is literally the already formalized
  rational deck automorphism `deckSchemeAut` of the cover scheme;
* `deckCoverAut_toHom_eq_integral`, `fullTargetAction_deckLift_toHom` — the
  adelic deck lift `δ = StandardModularDeckLift.deckLift` induces, through the
  already formalized Hecke action, exactly the transport of `Spec` of that
  integral involution;
* `isFinite_deckQuotientProj_rat`, `isFiniteLevelQuotient_deckQuotientProj_rat`,
  `etale_deck_rat_of_finitePresentation` — the finite order-two quotient of the
  level-three model, instantiated at the generic fibre, where nontriviality of
  the coordinate ring is available.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 3200000

namespace VasiuICM
namespace StandardModularDeckLiftIntegralComparison

open AlgebraicGeometry CategoryTheory
open StandardModularAdjointGenericObject StandardModularDeckTargetAction
open StandardModularIntegralDeckQuotient StandardModularVa3FullHecke
open StandardModularDeckCharacter StandardModularDeckLift
open StandardModularIntegralLevelThree hiding b c base_relation coordinate_relation
  b_isUnit c_isUnit

/-- The rational level-three coordinate ring is nonzero. -/
instance nontrivial_coordinateRing_rat : Nontrivial (CoordinateRing ℚ) :=
  StandardModularFineLevelThreeScheme.coordinateRing_nontrivial

/-- **The generic fibre of the integral deck involution is the rational deck
automorphism of the cover scheme.** -/
theorem specMap_integral_sigma_rat :
    Spec.map (CommRingCat.ofHom (StandardModularIntegralDeckInvolution.sigmaRingHom ℚ)) =
      deckSchemeAut := by
  rw [deckSchemeAut]
  congr 1

variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

/-- The already formalized deck automorphism of the cover generic object is
`Spec` of the integral deck involution. -/
theorem deckCoverAut_toHom_eq_integral :
    (deckCoverAut p hp).toHom =
      Spec.map (CommRingCat.ofHom (StandardModularIntegralDeckInvolution.sigmaRingHom ℚ)) := by
  rw [deckCoverAut_toHom, specMap_integral_sigma_rat]

/-- **The automorphism induced by the adelic deck lift is the transport of
`Spec` of the integral deck involution.** -/
theorem fullTargetAction_deckLift_toHom :
    (fullTargetAction p hp hp5 standardModularDeckCharacter deckLift).toHom =
      (coverToTargetIso p hp hp5).inv ≫
        Spec.map (CommRingCat.ofHom (StandardModularIntegralDeckInvolution.sigmaRingHom ℚ)) ≫
          (coverToTargetIso p hp hp5).hom := by
  rw [StandardModularDeckLiftAction.fullTargetAction_deckLift p hp hp5, deckTargetAction,
    Va3GenericComponentComparison.transportAction_toHom, deckCoverAction_generator,
    deckCoverAut_toHom_eq_integral]

/-! ## The finite order-two quotient at the generic fibre -/

theorem two_isUnit_rat : IsUnit (2 : ℚ) := by
  refine isUnit_iff_exists_inv.mpr ⟨(2 : ℚ)⁻¹, ?_⟩
  norm_num

/-- **The generic-fibre order-two deck quotient projection is finite.** -/
theorem isFinite_deckQuotientProj_rat : IsFinite (deckQuotientProj ℚ) :=
  isFinite_deckQuotientProj ℚ two_isUnit_rat

/-- **The generic-fibre order-two deck quotient projection is integral.** -/
theorem isIntegralHom_deckQuotientProj_rat : IsIntegralHom (deckQuotientProj ℚ) :=
  isIntegralHom_deckQuotientProj ℚ

/-- **The generic-fibre order-two deck quotient satisfies the full finite-level
quotient universal property**, against all scheme targets. -/
theorem isFiniteLevelQuotient_deckQuotientProj_rat :
    VasiuICM.FiniteLevel.IsFiniteLevelQuotient (deckSpecAction ℚ) ⊤ (deckQuotientProj ℚ) :=
  isFiniteLevelQuotient_deckQuotientProj ℚ two_isUnit_rat

/-- **The generic-fibre order-two deck quotient is an actual fpqc torsor.** -/
theorem isFpqcFreeQuotientAction_rat :
    VasiuICM.FiniteGroupQuotient.IsFpqcFreeQuotientAction ℚ (CoordinateRing ℚ) DeckGroup :=
  isFpqcFreeQuotientAction ℚ two_isUnit_rat

/-- **The generic-fibre quotient is finite étale** as soon as the cover is of
finite presentation over the invariants. -/
theorem etale_deck_rat_of_finitePresentation
    [Algebra.FinitePresentation
      (VasiuICM.FiniteGroupQuotient.invariantSubalgebra ℚ (CoordinateRing ℚ) DeckGroup)
      (CoordinateRing ℚ)] :
    Algebra.Etale
      (VasiuICM.FiniteGroupQuotient.invariantSubalgebra ℚ (CoordinateRing ℚ) DeckGroup)
      (CoordinateRing ℚ) :=
  etale_deck_of_finitePresentation ℚ two_isUnit_rat

end StandardModularDeckLiftIntegralComparison
end VasiuICM
