import RequestProject.Vasiu.StandardModularDeckLiftIntegralComparison
import RequestProject.Vasiu.StandardModularCorrectedCompactOpen
import RequestProject.Conditional.FiniteLevelQuotientFactorization

/-!
# The actual finite-level quotient of the integral level-three model by `H₀⁺`

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3: the quotient `𝒞_p → 𝒞_p/𝒽₀` of the
  selected integral component by the compact open subgroup `𝒽₀ ⊆ 𝒽`.
* `Va3_src/Va3_2003.tex`, §3.2.3(2): the finite-level quotients `𝓜/H` of an
  integral model by a compact open subgroup of the prime-to-`p` group.
* `Va3_src/Va3_2003.tex`, §3.4.5: `𝓜/H₀` is the quotient of `𝓜/H̃₀` by the
  finite group `H₀/H̃₀`.
* `Va3_src/Va3_2003.tex`, §3.2.7(2): the adjoint replacement; the residual
  order-two symmetry is the deck involution `σ : B ↦ B + C, C ↦ -C`.

## What is constructed here

The production choice `𝒽₀ = K(3)` acts trivially on the integral level-three
model, so its "quotient" is the identity and removes nothing.  The corrected
choice `H₀⁺ = ⟨K(3), δ⟩` of `StandardModularCorrectedCompactOpen` acts through
the order-two quotient `H₀⁺/K(3) ≃ ℤ/2` — the deck group — and the actual
quotient of the level-three model by that order-two action was constructed
integrally in `StandardModularIntegralDeckQuotient`.

This module joins the two:

* `correctedAmbientDeckAction` — the actual action of the whole ambient
  finite-adelic group `G₂(𝔸_f)` on the integral level-three model, through the
  level-three determinant character `χ` and the integral deck action;
* `correctedCompactOpen_deckCharacter_surjective` — `H₀⁺` surjects onto the
  deck group, i.e. §3.4.5's `H₀/H̃₀` is realized;
* `isFiniteLevelQuotient_correctedCompactOpen`,
  `correctedCompactQuotient` — the integral deck quotient **is** an actual
  finite-level quotient of the level-three model by `H₀⁺`, with the full
  universal property and no remaining boundary;
* `correctedCompactQuotient_proj_ne_id_of_two`,
  `correctedCompactQuotientProj_rat_not_isIso` — unlike the `K(3)` quotient,
  this one is genuinely nontrivial: the coordinate `C` is not invariant, and
  over `ℚ` the projection is the already formalized degree-two cover-to-adjoint
  morphism, which is not an isomorphism.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 3200000

namespace VasiuICM
namespace StandardModularCorrectedCompactQuotient

open AlgebraicGeometry CategoryTheory
open StandardModularDeckCharacter StandardModularDeckLift
open StandardModularCorrectedCompactOpen
open StandardModularIntegralDeckInvolution StandardModularIntegralDeckQuotient
open StandardModularDeckLiftIntegralComparison
open StandardModularIntegralLevelThree hiding b c base_relation coordinate_relation
  b_isUnit c_isUnit
open VasiuICM.FiniteGroupQuotient VasiuICM.FiniteLevel

variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

/-! ## The ambient action through the deck character -/

/-- **The actual action of the whole ambient finite-adelic group
`G₂(𝔸_f)` on the integral level-three model** ([Va3, §3.2.3(1)]): the ambient
element `g` acts by the deck involution `σ` if the level-three determinant
character `χ(g)` is nontrivial, and by the identity otherwise.

This is the integral counterpart of the generic action `fullTargetAction` of
`StandardModularVa3FullHeckeStabilizer`, which is the same composite at the
generic fibre (`StandardModularDeckLiftAction.fullTargetAction_deckLift`). -/
def correctedAmbientDeckAction (R : Type) [CommRing R] :
    HeckeAction AmbientGroup (affineStructMap R (CoordinateRing R)) :=
  (deckSpecAction R).comp standardModularDeckCharacter

@[simp] theorem correctedAmbientDeckAction_apply (R : Type) [CommRing R] (g : AmbientGroup) :
    correctedAmbientDeckAction R g = deckSpecAction R (standardModularDeckCharacter g) := rfl

/-- **`H₀⁺` surjects onto the deck group** `H₀⁺/K(3) ≃ ℤ/2`: this is the
realization, at the corrected level, of the finite group `H₀/H̃₀` of
[Va3, §3.4.5].  The witness of the nontrivial class is the adelic deck lift
`δ`. -/
theorem correctedCompactOpen_deckCharacter_surjective (d : DeckGroup) :
    ∃ g ∈ correctedCompactOpen p hp hp5, standardModularDeckCharacter g = d := by
  obtain ⟨g, hg⟩ := correctedCharacter_surjective p hp hp5 d
  exact ⟨g.1, g.2, hg⟩

/-! ## The finite-level quotient by the corrected level -/

variable (R : Type) [CommRing R]

/-- **The integral deck quotient is an actual finite-level quotient of the
level-three model by the corrected compact open subgroup `H₀⁺`**
([Va3, Lemma 6.2.3] together with [Va3, §3.4.5]).

The full universal property against all scheme targets is inherited from the
fpqc-torsor quotient `isFiniteLevelQuotient_deckQuotientProj`, transported
along the surjection `H₀⁺ ↠ H₀⁺/K(3)` by
`IsFiniteLevelQuotient.of_factorization`.  Nothing is postulated. -/
theorem isFiniteLevelQuotient_correctedCompactOpen (h2 : IsUnit (2 : R))
    [Nontrivial (CoordinateRing R)] :
    IsFiniteLevelQuotient (correctedAmbientDeckAction R) (correctedCompactOpen p hp hp5)
      (deckQuotientProj R) :=
  IsFiniteLevelQuotient.of_factorization (ρ := correctedAmbientDeckAction R)
    standardModularDeckCharacter (fun _ _ => rfl)
    (correctedCompactOpen_deckCharacter_surjective p hp hp5)
    (isFiniteLevelQuotient_deckQuotientProj R h2)

/-- **Va3 6.2.3's compact quotient datum at the corrected level.**  The actual
quotient scheme, the actual projection and the actual universal property, for
the actual compact open subgroup `H₀⁺` of the actual ambient group. -/
def correctedCompactQuotient (h2 : IsUnit (2 : R)) [Nontrivial (CoordinateRing R)] :
    FiniteLevelQuotient (correctedAmbientDeckAction R) (correctedCompactOpen p hp hp5) where
  Q := deckQuotientScheme R
  proj := deckQuotientProj R
  isQuotient := isFiniteLevelQuotient_correctedCompactOpen p hp hp5 R h2

@[simp] theorem correctedCompactQuotient_proj (h2 : IsUnit (2 : R))
    [Nontrivial (CoordinateRing R)] :
    (correctedCompactQuotient p hp hp5 R h2).proj = deckQuotientProj R := rfl

/-! ## The corrected quotient is genuinely nontrivial -/

/-- **The corrected level does not act trivially**: the coordinate `C` of the
level-three model is not a deck invariant, because `σ(C) = -C` and `C` is a
unit while `2` is invertible.  This is the precise sense in which the corrected
compact open subgroup — unlike the principal level-three subgroup — has
something to quotient out. -/
theorem c_notMem_invariantSubalgebra (h2 : IsUnit (2 : R)) [Nontrivial (CoordinateRing R)] :
    c R ∉ invariantSubalgebra R (CoordinateRing R) DeckGroup := by
  intro hc
  have hsig : sigmaRingHom R (c R) = c R := (mem_invariantSubalgebra_iff_sigma R (c R)).mp hc
  rw [sigmaRingHom_c] at hsig
  have h2c : (2 : CoordinateRing R) * c R = 0 := by linear_combination -hsig
  have h2u : IsUnit (2 : CoordinateRing R) := by
    have h := h2.map (algebraMap R (CoordinateRing R))
    rwa [map_ofNat] at h
  obtain ⟨v, hv⟩ := h2u.exists_left_inv
  have hc0 : c R = 0 := by
    calc c R = v * 2 * c R := by rw [hv, one_mul]
      _ = v * (2 * c R) := by ring
      _ = 0 := by rw [h2c, mul_zero]
  exact (c_isUnit R).ne_zero hc0

/-- **Over `ℚ` the corrected compact quotient is the degree-two cover-to-adjoint
morphism**, which is not an isomorphism
(`StandardModularAdjointGenericObject.coverToAdjointHom_not_isIso`).  So the
corrected level genuinely quotients, in contrast with the principal level-three
subgroup, whose quotient projection is the identity. -/
theorem correctedCompactQuotientProj_rat_not_isIso : ¬ IsIso (deckQuotientProj ℚ) := by
  intro h
  have hcomp : IsIso (deckQuotientProj ℚ ≫ (genericFibreAdjointIso).hom) := inferInstance
  rw [deckQuotientProj_genericFibreAdjointIso] at hcomp
  exact StandardModularAdjointGenericObject.coverToAdjointHom_not_isIso hcomp

/-- The corrected compact quotient at the generic fibre, packaged: the actual
finite-level quotient of the rational level-three model by `H₀⁺`, whose
projection is **not** invertible. -/
theorem correctedCompactQuotient_rat_proj_not_isIso :
    ¬ IsIso (correctedCompactQuotient p hp hp5 ℚ two_isUnit_rat).proj :=
  correctedCompactQuotientProj_rat_not_isIso

end StandardModularCorrectedCompactQuotient
end VasiuICM

/-! ## Soundness check -/

#print axioms VasiuICM.StandardModularCorrectedCompactQuotient.isFiniteLevelQuotient_correctedCompactOpen
#print axioms VasiuICM.StandardModularCorrectedCompactQuotient.correctedCompactQuotient
#print axioms VasiuICM.StandardModularCorrectedCompactQuotient.c_notMem_invariantSubalgebra
#print axioms VasiuICM.StandardModularCorrectedCompactQuotient.correctedCompactQuotient_rat_proj_not_isIso
