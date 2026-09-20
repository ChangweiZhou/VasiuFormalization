import RequestProject.Vasiu.StandardModularCorrectedCompactQuotient
import RequestProject.Conditional.VasiuProEtaleCover

/-!
# The corrected compact quotient is finite étale, hence a Vasiu pro-étale cover

Informal source references.

* `Va3_src/Va3_2003.tex`, §3.2.3(2): for a compact open subgroup `H₀` the model
  is a **pro-étale cover** of `𝓜/H₀`, and the transitions between finite levels
  are finite étale morphisms between schemes of finite type over `O`.
* `Va3_src/Va3_2003.tex`, Lemma 6.2.3: the Deligne-continuity clause of the
  compact quotient `𝒞_p → 𝒞_p/𝒽₀` (the field `realization` of the compact
  quotient datum).

## What is proved here

`StandardModularCorrectedCompactQuotient` exhibits the integral order-two deck
quotient as the actual finite-level quotient of the level-three model by the
corrected compact open subgroup `H₀⁺ = ⟨K(3), δ⟩`.  This module proves that this
quotient projection has the qualities [Va3, §3.2.3(2)] demands, over any
noetherian base in which `2` is invertible:

* `finiteType_coordinateRing` — the level-three coordinate ring is of finite
  type over the base (a localization of a quotient of a polynomial ring in two
  variables);
* `finiteType_invariantSubalgebra` — hence, by the Artin–Tate lemma applied to
  the module-finite extension of invariants, the deck invariants are of finite
  type over the base, so they form a noetherian ring
  (`isNoetherianRing_invariantSubalgebra`);
* `finitePresentation_deck` — therefore the cover is of finite presentation over
  the invariants, which is the one hypothesis the repository's torsor machinery
  still needed;
* `etale_deckQuotientProj`, `isFinite_and_etale_deckQuotientProj` — the
  projection is finite étale;
* `isVasiuProEtaleCover_deckQuotientProj` — and therefore a Vasiu pro-étale
  cover, i.e. the Deligne-continuity clause of Va3 6.2.3 holds for the corrected
  compact quotient.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 3200000

namespace VasiuICM
namespace StandardModularCorrectedCompactQuotient

open AlgebraicGeometry CategoryTheory
open StandardModularIntegralDeckInvolution StandardModularIntegralDeckQuotient
open StandardModularIntegralLevelThree hiding b c base_relation coordinate_relation
  b_isUnit c_isUnit
open VasiuICM.FiniteGroupQuotient

variable (R : Type) [CommRing R] [IsNoetherianRing R]

/-- **The level-three coordinate ring is of finite type over the base.**  It is
the localization, away from one element, of a quotient of the polynomial ring in
the two level-three coordinates. -/
instance finiteType_coordinateRing : Algebra.FiniteType R (CoordinateRing R) :=
  Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType R (AffineRing R)) inferInstance

/-- **The deck invariants are of finite type over the base**, by the Artin–Tate
lemma: the cover is of finite type over the base and module-finite over the
invariants, and the inclusion of the invariants is injective. -/
theorem finiteType_invariantSubalgebra (h2 : IsUnit (2 : R)) :
    Algebra.FiniteType R (invariantSubalgebra R (CoordinateRing R) DeckGroup) := by
  haveI := moduleFinite_invariant R h2
  have hC : (⊤ : Subalgebra R (CoordinateRing R)).FG :=
    (finiteType_coordinateRing R).1
  have hM : (⊤ : Submodule (invariantSubalgebra R (CoordinateRing R) DeckGroup)
      (CoordinateRing R)).FG := Module.Finite.fg_top
  exact ⟨fg_of_fg_of_fg R (invariantSubalgebra R (CoordinateRing R) DeckGroup)
    (CoordinateRing R) hC hM Subtype.val_injective⟩

/-- The deck invariants form a noetherian ring. -/
theorem isNoetherianRing_invariantSubalgebra (h2 : IsUnit (2 : R)) :
    IsNoetherianRing (invariantSubalgebra R (CoordinateRing R) DeckGroup) := by
  haveI := finiteType_invariantSubalgebra R h2
  exact Algebra.FiniteType.isNoetherianRing R _

/-- **The cover is of finite presentation over the deck invariants.**  This is
the last hypothesis of the repository's finite-étale torsor theorem; over a
noetherian base it is a consequence of finite type. -/
theorem finitePresentation_deck (h2 : IsUnit (2 : R)) :
    Algebra.FinitePresentation (invariantSubalgebra R (CoordinateRing R) DeckGroup)
      (CoordinateRing R) := by
  haveI := moduleFinite_invariant R h2
  haveI := isNoetherianRing_invariantSubalgebra R h2
  exact Algebra.FinitePresentation.of_finiteType.mp inferInstance

/-- **The corrected compact-quotient projection is étale**
([Va3, §3.2.3(2)]: the finite-level transitions are étale). -/
theorem etale_deckQuotientProj (h2 : IsUnit (2 : R)) [Nontrivial (CoordinateRing R)] :
    Etale (deckQuotientProj R) := by
  haveI := finitePresentation_deck R h2
  haveI : Algebra.Etale (invariantSubalgebra R (CoordinateRing R) DeckGroup)
      (CoordinateRing R) := etale_deck_of_finitePresentation R h2
  exact etale_specMap_of_etale

/-- **The corrected compact-quotient projection is finite étale.** -/
theorem isFinite_and_etale_deckQuotientProj (h2 : IsUnit (2 : R))
    [Nontrivial (CoordinateRing R)] :
    IsFinite (deckQuotientProj R) ∧ Etale (deckQuotientProj R) :=
  ⟨isFinite_deckQuotientProj R h2, etale_deckQuotientProj R h2⟩

/-- **The Deligne-continuity clause of Va3 6.2.3 at the corrected level**: the
quotient of the level-three model by `H₀⁺` is a Vasiu pro-étale cover, being a
one-stage finite étale surjection. -/
theorem isVasiuProEtaleCover_deckQuotientProj (h2 : IsUnit (2 : R))
    [Nontrivial (CoordinateRing R)] :
    ProEtale.IsVasiuProEtaleCover (deckQuotientProj R) :=
  ProEtale.isVasiuProEtaleCover_of_etale_surjective _ (etale_deckQuotientProj R h2)
    (surjective_deckQuotientProj R h2)

/-- The same statements at the generic fibre, where nontriviality of the
coordinate ring is available: the corrected compact quotient of the rational
level-three model is a finite étale Vasiu pro-étale cover. -/
theorem isVasiuProEtaleCover_deckQuotientProj_rat :
    ProEtale.IsVasiuProEtaleCover (deckQuotientProj ℚ) :=
  isVasiuProEtaleCover_deckQuotientProj ℚ
    StandardModularDeckLiftIntegralComparison.two_isUnit_rat

end StandardModularCorrectedCompactQuotient
end VasiuICM

/-! ## Soundness check -/

#print axioms VasiuICM.StandardModularCorrectedCompactQuotient.finiteType_invariantSubalgebra
#print axioms VasiuICM.StandardModularCorrectedCompactQuotient.finitePresentation_deck
#print axioms VasiuICM.StandardModularCorrectedCompactQuotient.etale_deckQuotientProj
#print axioms VasiuICM.StandardModularCorrectedCompactQuotient.isVasiuProEtaleCover_deckQuotientProj
