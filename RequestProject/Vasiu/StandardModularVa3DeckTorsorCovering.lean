import RequestProject.Vasiu.StandardModularVa3DeckTorsorReduction
import RequestProject.Vasiu.StandardModularVa3DescendedDeckCovering

/-!
# The degree-two deck torsor covering, unconditionally

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3: the compact quotient `𝒞_p ⟶ 𝒞_p/𝒽₀`.
* `Va3_src/Va3_2003.tex`, 6.1.2: the integral, étale, surjective degree-two
  Hodge-cover morphism `ν₁ : 𝓜₁ ⟶ 𝓜`.
* `Va3_src/Va3_2003.tex`, §3.4.5: quotient by a finite group.

## What is proved here

`deckTorsorCovering` — the geometric input isolated in
`StandardModularVa3BaseModelQuotient` is a **theorem**.

Its two ingredients are already in place:

* on the generic fibre the covering property holds
  (`twoGraphsCover_genericFibreMap_descendedToAmbient`), by transport from the
  affine rational deck torsor;
* the passage from the generic fibre to the integral model is
  `deckTorsorCovering_of_generic_graphs_cover`, which needs only separatedness
  and smoothness of the descended cover morphism.

The two group elements used are the identity and any element of the corrected
compact open subgroup `H₀⁺` whose level-three determinant character is the
nontrivial deck class; the stabilizer action is the deck action read through
that character (`descendedStabilizerAction_eq_deck`).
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
open StandardModularVa3FullHecke
open StandardModularDeckCharacter
open StandardModularCorrectedCompactQuotient
open Va3EffectiveGaloisComponentDescent
open VasiuICM.FiniteGroupQuotient

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime]

namespace ActualModularProductionInput

variable {five_le_p : 5 ≤ p} (M : ActualModularProductionInput p hp five_le_p)
variable (Y : Va3CorrectedHeckeInputs M)

/-- Equal endomorphisms have equal graph sections, hence the same range. -/
theorem mem_range_torsorGraph_congr {X Q : Scheme.{0}} {pi : X ⟶ Q} {phi phi' : X ⟶ X}
    {hphi : phi ≫ pi = pi} {hphi' : phi' ≫ pi = pi} (h : phi' = phi)
    {w : ↥(pullback pi pi)} (hw : w ∈ Set.range (torsorGraph pi phi hphi).base) :
    w ∈ Set.range (torsorGraph pi phi' hphi').base := by
  subst h
  exact hw

/-- **The remaining geometric input of the compact-quotient step is a
theorem**: the graph sections of the corrected order-two deck action cover the
fibre square of the descended cover morphism `ν : 𝒞_p ⟶ 𝓜_{O_(v₂)}`. -/
theorem deckTorsorCovering : DeckTorsorCovering M Y := by
  classical
  obtain ⟨d, hd, hchar⟩ :=
    correctedCompactOpen_deckCharacter_surjective p hp five_le_p
      (Multiplicative.ofAdd (1 : ZMod 2))
  refine deckTorsorCovering_of_generic_graphs_cover (iota := Bool) M Y
    (fun b => match b with
      | false => 1
      | true => ⟨d, Subgroup.mem_top d⟩) ?_ ?_
  · rintro (_ | _)
    · exact Subgroup.one_mem _
    · exact hd
  · intro w
    obtain ⟨phi, hphi, hinv, hw⟩ :=
      (twoGraphsCover_genericFibreMap_descendedToAmbient M M.va3K).exists_mem_range_torsorGraph w
    have hone : (correctedStabilizerAction M Y 1).toHom = 𝟙 _ := by
      rw [map_one, FiniteLevel.AutOver.toHom_one]
    have hgen : (correctedStabilizerAction M Y ⟨d, Subgroup.mem_top d⟩).toHom =
        (M.descendedDeckAction M.va3K (Multiplicative.ofAdd (1 : ZMod 2))).toHom := by
      have hstab : correctedStabilizerAction M Y ⟨d, Subgroup.mem_top d⟩ =
          M.descendedDeckAction M.va3K (standardModularDeckCharacter d) :=
        M.descendedStabilizerAction_eq_deck M.va3K
          StandardModularAdelicTopologicalGroup.fullAmbientGroup_isTopologicalGroup
          StandardModularAdelicTopologicalGroup.fullAmbientGroup_locallyCompact
          StandardModularAdelicTopologicalGroup.fullAmbientGroup_totallyDisconnected
          ⟨d, Subgroup.mem_top d⟩
      rw [hstab, hchar]
    rcases hphi with rfl | rfl
    · exact ⟨false, mem_range_torsorGraph_congr
        ((ICMGeometry.genericFibreMap_congr _ (Category.id_comp _) hone).trans
          (ICMGeometry.genericFibreMap_id _)) hw⟩
    · exact ⟨true, mem_range_torsorGraph_congr
        (ICMGeometry.genericFibreMap_congr _ _ hgen) hw⟩

/-! ## The unconditional endpoints -/

/-- **The descended cover morphism is a global fpqc `ℤ/2`-torsor**, with no
remaining geometric input. -/
theorem isGlobalFpqcTorsor_descendedCoverMorphism_unconditional :
    IsGlobalFpqcTorsor (correctedStabilizerAction M Y)
      (Y.va3HCorrected).compactOpen.toSubgroup (descendedCoverMorphism M) :=
  isGlobalFpqcTorsor_descendedCoverMorphism M Y (deckTorsorCovering M Y)

/-- **The exact deck quotient theorem, unconditionally**: the actual
Hodge-cover morphism `ν : 𝒞_p ⟶ 𝓜_{O_(v₂)}` exhibits the actual adjoint base
model as the quotient of `𝒞_p` by the corrected compact open subgroup, with
the universal property against all scheme targets. -/
theorem isFiniteLevelQuotient_descendedCoverMorphism_unconditional :
    FiniteLevel.IsFiniteLevelQuotient (correctedStabilizerAction M Y)
      (Y.va3HCorrected).compactOpen.toSubgroup (descendedCoverMorphism M) :=
  isFiniteLevelQuotient_descendedCoverMorphism M Y (deckTorsorCovering M Y)

/-- **Va3 6.2.3's field `R`**, realized by the actual adjoint base model, with
no remaining geometric input. -/
def va3RBaseFinal :
    Va3TargetComponentCompactQuotientData M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K M.va3Q Y.va3HCorrected :=
  va3RBase M Y (deckTorsorCovering M Y)

/-- **Va3 6.2.3's field `F` at the corrected compact open subgroup**, with no
remaining geometric input. -/
def va3FFinal :
    Va3CompactQuotientProFinite M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K M.va3Q Y.va3HCorrected Y.va3RCorrected :=
  va3FCorrected M Y (deckTorsorCovering M Y)

/-- **Va3 6.2.3's field `T` at the corrected compact open subgroup**, with no
remaining geometric input, and with no purity theorem and no pro-étale descent
of the extension property. -/
def va3TFinal :
    Va3CompactQuotientExtensionPropertyDescent M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K M.va3Q Y.va3HCorrected Y.va3RCorrected :=
  va3TCorrected M Y (deckTorsorCovering M Y)

/-- **Va3 6.2.3's field `V` at the corrected compact open subgroup**, with no
remaining geometric input. -/
def va3VFinal := va3VComplete M Y (deckTorsorCovering M Y)

/-- **Va3 Lemma 6.2.3's source package at the corrected compact open subgroup
`H₀⁺`, with all seventeen fields supplied internally and no argument beyond
the corrected-Hecke bundle `Y`.** -/
def va3SourceDataProducerCorrectedFinal : Va3Lemma623SourceData M.transferData :=
  va3SourceDataProducerCorrectedComplete M Y (deckTorsorCovering M Y)

end ActualModularProductionInput

end StandardModularActualProduction

end VasiuICM

/-! ## Soundness check -/

#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.deckTorsorCovering
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.isFiniteLevelQuotient_descendedCoverMorphism_unconditional
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3TFinal
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3FFinal
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3SourceDataProducerCorrectedFinal
