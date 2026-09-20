import RequestProject.Vasiu.StandardModularDeckGenericQuotient
import RequestProject.Conditional.GraphsCoverTransport

/-!
# The generic degree-two deck cover is a topological `ℤ/2`-torsor

Informal source references.

* `Va3_src/Va3_2003.tex`, §3.2.7(2): the adjoint replacement and the residual
  order-two deck symmetry of the fine level-three cover.
* `Va3_src/Va3_2003.tex`, §3.4.5: a quotient by a finite group and its torsor
  property.

## What is proved here

`StandardModularDeckGenericQuotient` proves that the generic cover-to-adjoint
morphism is the *categorical* quotient by the deck involution.  Here the same
chain of identifications is run for the *topological* torsor statement
`TwoGraphsCover`: the two graph sections `x ↦ (x, x)` and `x ↦ (x, σ x)` cover
the fibre square.

* `twoGraphsCover_deckQuotientProj_rat` — the affine base case, from
  `VasiuICM.FiniteGroupQuotient.exists_mem_range_torsorGraph_quotientProj`
  applied to the rational deck torsor;
* `twoGraphsCover_coverToAdjointHom` — the same for the already formalized
  degree-two cover-to-adjoint morphism;
* `twoGraphsCover_targetToAdjoint` — the same for the toric-target-to-adjoint
  morphism of the actual modular generic package.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 3200000

namespace VasiuICM
namespace StandardModularGenericDeckCovering

open AlgebraicGeometry CategoryTheory Limits
open VasiuICM.FiniteGroupQuotient
open StandardModularAdjointGenericObject StandardModularDeckTargetAction
open StandardModularIntegralDeckQuotient StandardModularExactGenericPackage
open StandardModularDeckLiftIntegralComparison
open StandardModularIntegralLevelThree hiding b c base_relation coordinate_relation
  b_isUnit c_isUnit

/-- **The affine base case**: the two graph sections of the rational integral
deck quotient cover its fibre square, because the rational cover is an fpqc
`ℤ/2`-torsor over its deck invariants. -/
theorem twoGraphsCover_deckQuotientProj_rat :
    TwoGraphsCover (deckQuotientProj ℚ) deckSchemeAut := by
  intro z
  obtain ⟨gamma, w, hw⟩ :=
    exists_mem_range_torsorGraph_quotientProj isFpqcFreeQuotientAction_rat z
  rcases deckGroup_cases gamma with rfl | rfl
  · refine ⟨𝟙 _, Or.inl rfl, _, torsorGraph_fst _ _ _, ?_, w, hw⟩
    rw [torsorGraph_snd, map_one, FiniteLevel.AutOver.toHom_one]
  · refine ⟨deckSchemeAut, Or.inr rfl, _, torsorGraph_fst _ _ _, ?_, w, hw⟩
    rw [torsorGraph_snd]
    show (deckSpecAction ℚ (Multiplicative.ofAdd (1 : ZMod 2))).toHom = deckSchemeAut
    rw [StandardModularDeckGenericQuotient.deckSpecAction_generator_toHom ℚ,
      specMap_integral_sigma_rat]

/-- **The generic cover-to-adjoint morphism is a topological deck torsor.** -/
theorem twoGraphsCover_coverToAdjointHom :
    TwoGraphsCover coverToAdjointHom deckSchemeAut :=
  (twoGraphsCover_deckQuotientProj_rat.comp_iso genericFibreAdjointIso).congr
    deckQuotientProj_genericFibreAdjointIso rfl

variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

/-- **The toric-target-to-adjoint morphism of the actual modular generic
package is a topological deck torsor.** -/
theorem twoGraphsCover_targetToAdjoint :
    TwoGraphsCover (exactModularGenericPackage p hp hp5).targetToAdjoint
      (deckTargetAction p hp hp5 (Multiplicative.ofAdd (1 : ZMod 2))).toHom := by
  have h := twoGraphsCover_coverToAdjointHom.iso_comp (coverToTargetIso p hp hp5)
  refine h.congr rfl ?_
  rw [deckTargetAction, Va3GenericComponentComparison.transportAction_toHom,
    deckCoverAction_generator, deckCoverAut_toHom]

end StandardModularGenericDeckCovering
end VasiuICM
