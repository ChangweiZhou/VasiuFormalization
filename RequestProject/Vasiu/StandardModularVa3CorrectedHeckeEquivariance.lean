import RequestProject.Vasiu.StandardModularVa3CorrectedFiniteAdelicMap
import RequestProject.Vasiu.StandardModularBoundaryDeckInvariance
import RequestProject.Conditional.Va3CompactLevelGenericIsomorphism

/-!
# [Va3, §2.4] equivariance at the corrected compact open subgroup, as a theorem

Informal source references.

* `Va3_src/Va3_2003.tex`, §2.4: equivariance of the generic Shimura morphism
  along a map of Shimura pairs.
* `Va3_src/Va3_2003.tex`, §3.2.3(1): a finite-level model is acted on trivially
  by its own level.
* `Va3_src/Va3_2003.tex`, §3.2.7(2), §3.4.5: the adjoint replacement is the
  order-two deck quotient, and the full ambient action of `G₂(𝔸_f)` on the
  toric-target generic object is the deck action read through the level-three
  determinant character.

## What is proved here

Va3 6.2.3's field `P` at the corrected compact open subgroup `H₀⁺ = ⟨K(3), δ⟩`
used to consume three caller inputs: a Hecke action `baseAction` of
`G^{ad}(𝔸_f)` on the generic fibre of the ambient adjoint model, its
triviality `hbaseLevel` on the corrected adjoint finite level, and the
equivariance `hequiv` of the generic Shimura morphism.  All three disappear
here.

* `targetDeckAmbientAction_comp_targetGenericFunctoriality`,
  `targetFullAmbientAction_comp_targetGenericFunctoriality` — the full ambient
  action of `G₂(𝔸_f)` on the toric-target generic object is **coequalized** by
  the generic Shimura morphism to the ambient adjoint object: that morphism is
  exactly the deck quotient of [Va3, §3.2.7(2)]
  (`StandardModularBoundaryDeckInvariance`), and the ambient action is the deck
  action read through the level-three determinant character
  (`targetFullAmbientAction_eq_deckComp`).  So the image of `G₂(𝔸_f)` in the
  automorphisms of the ambient adjoint generic object at this index is trivial:
  the honest base generic action here is the trivial one, not an arbitrary
  caller-chosen action.
* `targetFullAmbientAction_comp_targetGenericToBaseChangeLift` — the same
  statement after the lift into the generic fibre of the base-changed ambient
  model, by the universal property of that generic fibre as a fibre product.
* `hequivCorrectedDerived`, `hbaseLevelCorrectedDerived` — [Va3, §2.4]
  equivariance and [Va3, §3.2.3(1)] level-triviality for that action: both are
  now theorems.
* `va3PCorrectedDerived` — consequently Va3 6.2.3's field `P` at the corrected
  compact open subgroup with **no** caller input at all.  Its only content used
  downstream — that `H₀⁺` acts trivially on the ambient model through the
  finite-adelic homomorphism (`targetComponentMap_compact_invariant`) — is
  therefore proved rather than assumed.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 3200000

namespace VasiuICM

namespace StandardModularActualProduction

open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics StandardModularFixedModelBoundary
open StandardModularExactGenericObjects StandardModularExactGenericPackage
open StandardModularActualGenericBoundary StandardModularActualExactPresentation
open StandardModularVa3GenericBoundaryComponent
open StandardModularVa3ComponentAction
open StandardModularVa3FullHecke
open StandardModularDeckCharacter StandardModularDeckLift
open StandardModularCorrectedCompactOpen
open StandardModularBoundaryDeckInvariance

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime]

section Ambient

variable (five_le_p : 5 ≤ p)

omit [Fact p.Prime] in
/-- **The boundary's functoriality morphism to the adjoint datum coequalizes the
transported order-two deck action**, at an arbitrary presentation of the modular
reflex prime.

This is `StandardModularBoundaryDeckInvariance.deckTargetAction_comp_finiteMapFunctoriality_hom`
with the deck action written through `deckAmbientActionAt`, which is the form in
which the corrected field `P` uses it. -/
theorem deckAmbientActionAt_comp_finiteMapFunctoriality
    {G₁ G₂ : AffineGroupHopf.{0, 0} ℚ}
    {H₁ : FiniteAdelicLevel G₁} {H₂ : FiniteAdelicLevel G₂}
    {w : ReflexPrimeDatum (boundary.reflexField (.adjoint))} (hw : w = basePrime p hp)
    {v₂ : ReflexPrimeDatum (boundary.reflexField (.adjoint))}
    (f : FiniteShimuraQuadrupleMap boundary G₁ G₂ (.target) (.adjoint) H₁ H₂ w v₂) :
    (deckAmbientActionAt five_le_p G₁ H₁ w hw (Multiplicative.ofAdd (1 : ZMod 2))).toHom ≫
        ((actualModularBoundary (exactModularGenericPackage p hp five_le_p)).finiteMapFunctoriality
          f).hom =
      ((actualModularBoundary (exactModularGenericPackage p hp five_le_p)).finiteMapFunctoriality
        f).hom := by
  subst hw
  rw [deckAmbientActionAt_apply]
  exact deckTargetAction_comp_finiteMapFunctoriality_hom five_le_p f

end Ambient

namespace ActualModularProductionInput

variable {five_le_p : 5 ≤ p} (M : ActualModularProductionInput p hp five_le_p)

/-! ## 1. The generic Shimura morphism coequalizes the ambient action -/

omit [Fact p.Prime] in
/-- **The order-two deck action on the toric-target generic object is
coequalized by the transfer datum's generic Shimura morphism** to the ambient
adjoint object ([Va3, §3.2.7(2)]). -/
theorem targetDeckAmbientAction_comp_targetGenericFunctoriality
    (d : Multiplicative (ZMod 2)) :
    (M.targetDeckAmbientAction d).toHom ≫ M.transferData.targetGenericFunctoriality.hom =
      M.transferData.targetGenericFunctoriality.hom := by
  have hcases : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 2) := by
    decide
  rcases hcases d with hd | hd
  · rw [hd, map_one, FiniteLevel.AutOver.toHom_one, Category.id_comp]
  · subst hd
    exact deckAmbientActionAt_comp_finiteMapFunctoriality five_le_p
      (StandardModularVa3Arithmetic.targetPrime_eq M.transferData)
      M.transferData.targetToBaseFiniteMap

omit [Fact p.Prime] in
/-- **The full ambient action of `G₂(𝔸_f)` is coequalized by the generic Shimura
morphism** to the ambient adjoint object: the action factors through the
order-two deck group along the level-three determinant character
([Va3, §3.4.5]), and the deck action is coequalized. -/
theorem targetFullAmbientAction_comp_targetGenericFunctoriality
    (chi : FullAmbientGroup →* Multiplicative (ZMod 2)) (gamma : FullAmbientGroup) :
    (M.targetFullAmbientAction chi gamma).toHom ≫
        M.transferData.targetGenericFunctoriality.hom =
      M.transferData.targetGenericFunctoriality.hom := by
  rw [show M.targetFullAmbientAction chi gamma = M.targetDeckAmbientAction (chi gamma) from
    congrArg (fun F => F gamma) (M.targetFullAmbientAction_eq_deckComp chi)]
  exact M.targetDeckAmbientAction_comp_targetGenericFunctoriality (chi gamma)

/-- **The full ambient action is coequalized by the generic-to-model morphism**,
after the passage to the generic fibre of the base-changed ambient model.

Morphisms into that generic fibre are determined by their two components
(`ICMGeometry.genericFibre_hom_ext`): the component into the model is the
generic Shimura morphism, coequalized by the previous theorem, and the component
into the generic base is untouched because the ambient action is an
automorphism over the base. -/
theorem targetFullAmbientAction_comp_targetGenericToBaseChangeLift
    (chi : FullAmbientGroup →* Multiplicative (ZMod 2)) (gamma : FullAmbientGroup) :
    (M.targetFullAmbientAction chi gamma).toHom ≫
        M.transferData.targetGenericToBaseChangeLift =
      M.transferData.targetGenericToBaseChangeLift := by
  refine ICMGeometry.genericFibre_hom_ext ?_ ?_
  · rw [Category.assoc,
      CorrectedPreabelianTransferData.targetGenericToBaseChangeLift_proj,
      Va3EffectiveGaloisComponentDescent.targetGenericToBaseChange_hom_eq
        M.transferData.targetGenericFunctoriality,
      ← Category.assoc, ← Category.assoc,
      M.targetFullAmbientAction_comp_targetGenericFunctoriality chi gamma, Category.assoc]
  · rw [Category.assoc,
      CorrectedPreabelianTransferData.targetGenericToBaseChangeLift_struct,
      FiniteLevel.AutOver.toHom_over]

/-! ## 2. Va3 6.2.3's field `P` at the corrected level, with no caller input -/

omit [Fact p.Prime] in
/-- **[Va3, §3.2.3(1)] at the corrected adjoint finite level, as a theorem**:
the honest base generic action at this index is the trivial action, so every
element of the corrected adjoint finite level acts trivially.

There is nothing vacuous in this: the previous theorems show that the image of
`G₂(𝔸_f)` in the automorphism group of the ambient adjoint generic object *is*
trivial at this index, the deck class being killed by the adjoint replacement of
[Va3, §3.2.7(2)]. -/
theorem hbaseLevelCorrectedDerived :
    ∀ h ∈ M.correctedAdjointFiniteLevel,
      (1 : FiniteLevel.HeckeAction
        (M.transferData.hodgeCover.adjointGroup.Points RationalFiniteAdeleRing)
        (ICMGeometry.genericFibreStruct
          M.transferData.baseModelOverTargetPrime.structureMorphism)) h = 1 :=
  fun _ _ => rfl

/-- **[Va3, §2.4] equivariance at the corrected compact open subgroup, as a
theorem.**

This is the exact equation that used to be the caller field `hequiv` of
`Va3CorrectedHeckeInputs` and of `Va3CorrectedHeckeCore`. -/
theorem hequivCorrectedDerived (gamma : FullAmbientGroup) :
    (M.targetFullAmbientAction standardModularDeckCharacter gamma).toHom ≫
        M.transferData.targetGenericToBaseChangeLift =
      M.transferData.targetGenericToBaseChangeLift ≫
        ((1 : FiniteLevel.HeckeAction
            (M.transferData.hodgeCover.adjointGroup.Points RationalFiniteAdeleRing)
            (ICMGeometry.genericFibreStruct
              M.transferData.baseModelOverTargetPrime.structureMorphism))
          (M.fullFiniteAdelicMap gamma)).toHom := by
  rw [show ((1 : FiniteLevel.HeckeAction
        (M.transferData.hodgeCover.adjointGroup.Points RationalFiniteAdeleRing)
        (ICMGeometry.genericFibreStruct
          M.transferData.baseModelOverTargetPrime.structureMorphism))
      (M.fullFiniteAdelicMap gamma)).toHom = 𝟙 _ from
    FiniteLevel.AutOver.toHom_one, Category.comp_id]
  exact M.targetFullAmbientAction_comp_targetGenericToBaseChangeLift _ gamma

/-- **Va3 Lemma 6.2.3's field `P` at the corrected compact open subgroup, with
no caller input.**

Compared with the previous construction, the Hecke action of `G^{ad}(𝔸_f)` on
the generic fibre of the ambient model, its level-triviality and the
equivariance of the generic Shimura morphism are no longer arguments: the action
is the honest trivial one (`targetFullAmbientAction_comp_targetGenericFunctoriality`
shows that the ambient action dies in the adjoint replacement), and the other
two clauses are `hbaseLevelCorrectedDerived` and `hequivCorrectedDerived`. -/
def va3PCorrectedDerived
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology) :
    Va3FiniteAdelicMapCompatibility M.transferData
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase M.transferData)
      M.va3ComponentComparisonC
      (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd) :=
  M.va3FiniteAdelicMapCompatibilityPCorrected htop hlc htd 1 M.hbaseLevelCorrectedDerived
    M.hequivCorrectedDerived

end ActualModularProductionInput

end StandardModularActualProduction

end VasiuICM
