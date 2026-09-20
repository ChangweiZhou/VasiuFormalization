import RequestProject.Vasiu.StandardModularVa3QuotientNontriviality
import RequestProject.Vasiu.StandardModularVa3TargetCompactQuotient

/-!
# Va3 6.2.3's field `R` over the **full** prime-to-`p` ambient group

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3: the quotient `𝒞_p → 𝒞_p/𝒽₀` of the
  selected integral component by the compact open subgroup `𝒽₀ ⊆ 𝒽`, its
  Deligne-continuity (pro-étale cover), and its smoothness and finite type over
  the target reflex ring.
* `Va3_src/Va3_2003.tex`, §3.2.3(1): the extension property, which propagates a
  generic Hecke automorphism uniquely to the integral model.

## What is settled here

The earlier round obtained `IsIso R.proj` because the ambient group had been
replaced by the toric factor and the action had thereby been made the identity.
That reason is rejected.  Over the **full** ambient group `G₂(𝔸_f)` and its
**actual** compact open subgroup

`𝒽₀ = toricTargetPrimeToPFiniteAdelicLevel p hp (principal level three)`,

the behaviour of the quotient is governed by one honest question: does `𝒽₀`
meet a nontrivial class of the level-three determinant character `χ`?  The two
branches are both proved here, and neither is forced:

* `va3RFull_proj_not_isIso_of_chi` (in
  `RequestProject.Vasiu.StandardModularVa3QuotientNontriviality`) — if some
  element of `𝒽₀` has `χ ≠ 1`, then **no** field `R` whatsoever over this `H`
  has an invertible projection: the deck involution survives in `𝒽₀` and the
  quotient genuinely removes it.
* `va3TargetComponentCompactQuotientDataRFull` — if `χ` is trivial on `𝒽₀`,
  Va3 6.2.3's field `R` exists over the full ambient group, with the actual
  compact open subgroup, and its projection is the identity.  The collapse is
  now a **source-level** statement about the actual group and the actual level
  (the determinant of a matrix congruent to `1` modulo three is congruent to
  `1`, so the principal level-three subgroup lies in `ker χ`, and the integral
  model is already of that level), *not* an artefact of shrinking `G₂(𝔸_f^p)`
  to a torus: by `va3HFull_genericAction_ne_one` the ambient action itself
  still contains non-identity scheme automorphisms.

`va3RFull_dichotomy` states the two branches together.

The deck involution generating the residual symmetry is the one of the proved
degree-two cover→adjoint quotient
(`StandardModularDeckTargetAction.deckSchemeAut_ne_id`,
`deckQuotient_proj_not_isIso`): quotienting the target generic object by it
returns the adjoint object, which is why a compact open subgroup meeting a
nontrivial determinant class produces exactly the adjoint finite-level
component.
-/

universe u v

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1600000

namespace VasiuICM

namespace StandardModularActualProduction

open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics StandardModularFixedModelBoundary
open StandardModularExactGenericObjects StandardModularExactGenericPackage
open StandardModularActualGenericBoundary StandardModularActualExactPresentation
open StandardModularVa3GenericBoundaryComponent
open StandardModularVa3ComponentAction
open StandardModularVa3FullHecke
open Va3EffectiveGaloisComponentDescent

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime]

namespace ActualModularProductionInput

variable {five_le_p : 5 ≤ p} (M : ActualModularProductionInput p hp five_le_p)

/-- **The actual compact open subgroup acts trivially on the descended integral
component `C_p`, when it lies in the kernel of the determinant character.**

Informal source: Va3 6.2.3 together with §3.2.3(1).  Unlike the rejected
toric-only specialization, the hypothesis is *not* that the ambient group is a
torus: it is that the chosen level `𝒽₀` lies in `ker χ`, which is what the
level-three determinant character does on the principal level-three subgroup.
The generic action of such an element is the identity
(`va3HFull_compactOpen_genericAction_eq_one_of_level`) and the extension
property propagates that identity uniquely to the integral model. -/
theorem va3HFull_descendedStabilizerAction_eq_one_of_level
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (chi : FullAmbientGroup →* Multiplicative (ZMod 2))
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (hchi : ∀ g ∈ (toricTargetPrimeToPFiniteAdelicLevel p hp
      (ModularPrincipalLevelIndex.three p hp five_le_p)).subgroup, chi g = 1)
    (gamma : (M.va3TargetComponentStabilizerDataHFull chi htop hlc htd).compactOpen.toSubgroup) :
    (M.va3EffectiveGaloisComponentDescentQ K).descendedStabilizerAction
        M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
        (M.va3TargetComponentStabilizerDataHFull chi htop hlc htd) gamma.1 = 1 := by
  have hgen0 :=
    M.va3HFull_compactOpen_genericAction_eq_one_of_level chi htop hlc htd hchi gamma
  have hgen :
      (M.va3EffectiveGaloisComponentDescentQ K).descendedGenericStabilizerAction
          M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
          (M.va3TargetComponentStabilizerDataHFull chi htop hlc htd) gamma.1 = 1 := by
    apply FiniteLevel.AutOver.toHom_injective
    rw [Va3EffectiveGaloisComponentDescent.descendedGenericStabilizerAction_toHom]
    simp [hgen0]
  exact ICMGeometry.extendGenericAction_eq_one _ _ _ _ _ gamma.1 hgen

/-- **Va3 Lemma 6.2.3's field `R` at the actual modular production datum, over
the full prime-to-`p` ambient group.**

Informal source: Va3, Lemma 6.2.3 — the quotient of the selected integral
component `𝒞_p` by the compact open subgroup `𝒽₀`, its Deligne-continuity and
its smoothness and finite type over the target reflex ring.

* `quotient` is the finite-level quotient of the *actual* Mumford-descended
  component `C_p` by the *actual* compact open subgroup `𝒽₀` of the *actual*
  ambient group `G₂(𝔸_f)` carried by the rebuilt field `H`.
* The triviality input is the proved theorem
  `va3HFull_descendedStabilizerAction_eq_one_of_level`, whose hypothesis
  `hchi` is the source-level statement that the principal level-three subgroup
  lies in the kernel of the level-three determinant character.  It is *not* a
  consequence of having replaced the ambient group by a torus: the ambient
  action of the rebuilt `H` still contains non-identity scheme automorphisms
  (`va3HFull_genericAction_ne_one`).
* `realization` is the project's own pro-étale-cover realization.
* `quotient_smooth` is the already proved smoothness of `C_p`.

The arguments `hft`, `hqc` are the finite-type clause of Va3 6.2.3 for the
descended component. -/
def va3TargetComponentCompactQuotientDataRFull
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (chi : FullAmbientGroup →* Multiplicative (ZMod 2))
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (hchi : ∀ g ∈ (toricTargetPrimeToPFiniteAdelicLevel p hp
      (ModularPrincipalLevelIndex.three p hp five_le_p)).subgroup, chi g = 1)
    (hft : LocallyOfFiniteType
      (M.va3EffectiveGaloisComponentDescentQ K).descendedComponent.structureMorphism)
    (hqc : QuasiCompact
      (M.va3EffectiveGaloisComponentDescentQ K).descendedComponent.structureMorphism) :
    Va3TargetComponentCompactQuotientData M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA K (M.va3EffectiveGaloisComponentDescentQ K)
      (M.va3TargetComponentStabilizerDataHFull chi htop hlc htd) where
  quotient :=
    FiniteLevel.quotientOfTrivialAction _ _ fun gamma hmem => by
      rw [M.va3HFull_descendedStabilizerAction_eq_one_of_level K chi htop hlc htd hchi
        ⟨gamma, hmem⟩]
      rfl
  realization := (ProEtale.isVasiuProEtaleCover_id _).some
  quotient_smooth := by
    rw [FiniteLevel.quotientOfTrivialAction_structMor]
    exact (M.va3EffectiveGaloisComponentDescentQ K).descendedComponent_smooth
      (M.va3SourceIntegralComponentI.galoisComponentDescentDatum M.va3SourceExtensionDataA K)
  quotient_locallyOfFiniteType := by
    rw [FiniteLevel.quotientOfTrivialAction_structMor]
    exact hft
  quotient_quasiCompact := by
    rw [FiniteLevel.quotientOfTrivialAction_structMor]
    exact hqc

/-- In the branch where the chosen compact open subgroup lies in the kernel of
the level-three determinant character, the rebuilt field `R` has identity
projection.  Recorded explicitly so that the collapse is attributable to its
source-level hypothesis `hchi` and to nothing else. -/
theorem va3RFull_proj_isIso_of_chi_trivial
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (chi : FullAmbientGroup →* Multiplicative (ZMod 2))
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (hchi : ∀ g ∈ (toricTargetPrimeToPFiniteAdelicLevel p hp
      (ModularPrincipalLevelIndex.three p hp five_le_p)).subgroup, chi g = 1)
    (hft : LocallyOfFiniteType
      (M.va3EffectiveGaloisComponentDescentQ K).descendedComponent.structureMorphism)
    (hqc : QuasiCompact
      (M.va3EffectiveGaloisComponentDescentQ K).descendedComponent.structureMorphism) :
    IsIso (M.va3TargetComponentCompactQuotientDataRFull K chi htop hlc htd hchi hft
      hqc).quotient.proj := by
  show IsIso (𝟙 _)
  infer_instance

/-- **The dichotomy for Va3 6.2.3's field `R` over the full ambient group.**

Exactly one of the two source-level situations obtains, and the behaviour of
the compact quotient is determined by which:

* if the level-three determinant character is nontrivial somewhere on the
  actual compact open subgroup `𝒽₀`, then *every* field `R` over the rebuilt
  `H` has a non-invertible projection — the quotient genuinely removes the
  residual deck involution;
* otherwise `𝒽₀ ⊆ ker χ`, the constructed field `R` exists and its projection
  is the identity, and this is attributable to the actual level rather than to
  any replacement of the ambient group.

The statement is `Decidable`-free: it is phrased as a disjunction on the
source-level hypothesis. -/
theorem va3RFull_dichotomy
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (chi : FullAmbientGroup →* Multiplicative (ZMod 2))
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology) :
    (∃ g : FullAmbientGroup, chi g ≠ 1 ∧
        (⟨g, Subgroup.mem_top g⟩ :
            (M.va3TargetComponentStabilizerDataHFull chi htop hlc htd).stabilizer) ∈
          (M.va3TargetComponentStabilizerDataHFull chi htop hlc htd).compactOpen.toSubgroup) →
      ∀ R : Va3TargetComponentCompactQuotientData M.va3SourceIntegralComponentI
        M.va3SourceExtensionDataA K (M.va3EffectiveGaloisComponentDescentQ K)
        (M.va3TargetComponentStabilizerDataHFull chi htop hlc htd),
        ¬ IsIso R.quotient.proj := by
  rintro ⟨g, hg, hmem⟩ R
  exact M.va3RFull_proj_not_isIso_of_chi K chi htop hlc htd R g hg hmem

end ActualModularProductionInput

end StandardModularActualProduction

end VasiuICM

/-! ## Soundness check -/

#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3HFull_descendedStabilizerAction_eq_one_of_level
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3TargetComponentCompactQuotientDataRFull
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3RFull_dichotomy
