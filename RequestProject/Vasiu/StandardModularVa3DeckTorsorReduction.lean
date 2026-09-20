import RequestProject.Vasiu.StandardModularVa3BaseModelQuotient
import RequestProject.Conditional.GenericTwoGraphCovering

/-!
# The remaining input of the compact-quotient step lives on the generic fibre

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3 and 6.1.2: the compact quotient of the
  selected integral component and the degree-two Hodge-cover morphism.
* `Va3_src/Va3_2003.tex`, 3.2.3 1): integral canonical models are faithfully
  flat over the discrete valuation ring.

## What is proved here

`DeckTorsorCovering` — the single geometric input left in
`StandardModularVa3BaseModelQuotient`, from which Va3 6.2.3's fields `T` and
`F` (and hence the full seventeen-field package) follow — is implied by the
*same* covering statement **on the generic fibre**:
`deckTorsorCovering_of_generic_graphs_cover`.

The passage from the generic fibre to the integral model needs no further
input: the graph ranges are closed because the descended cover morphism is
integral, hence separated; the image of the generic fibre of the fibre square
is dense because that fibre square is smooth over the discrete valuation ring
(the descended cover morphism is étale and `𝒞_p` is smooth); and a closed set
containing a dense set is everything
(`FiniteGroupQuotient.graphs_cover_of_generic_graphs_cover`).

So the whole remaining content of the compact-quotient step is the statement
that the *generic* degree-two cover of Shimura varieties is a `ℤ/2`-torsor in
the topological sense: its two graph sections exhaust the generic fibre square.
No purity theorem, no pro-étale descent of the extension property, and no
identification with the concrete finite level-three model is involved.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1600000

namespace VasiuICM

namespace StandardModularActualProduction

open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics StandardModularFixedModelBoundary
open StandardModularExactGenericObjects StandardModularExactGenericPackage
open StandardModularActualGenericBoundary StandardModularActualExactPresentation
open StandardModularVa3FullHecke
open Va3EffectiveGaloisComponentDescent
open VasiuICM.FiniteGroupQuotient

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime]

namespace ActualModularProductionInput

variable {five_le_p : 5 ≤ p} (M : ActualModularProductionInput p hp five_le_p)
variable (Y : Va3CorrectedHeckeInputs M)

/-- The descended cover morphism is a morphism over `Spec O_(v₂)`. -/
theorem descendedCoverMorphism_over :
    descendedCoverMorphism M ≫ M.transferData.baseModelOverTargetPrime.structureMorphism =
      M.va3Q.descendedComponent.structureMorphism :=
  M.va3Q.descendedToAmbient_over M.va3SourceIntegralComponentI
    M.va3SourceExtensionDataA M.va3K

/-- The generic fibre of the descended cover morphism: the degree-two
cover-to-adjoint morphism of generic Shimura varieties. -/
def genericCoverMorphism :
    ICMGeometry.genericFibre M.va3Q.descendedComponent.structureMorphism ⟶
      ICMGeometry.genericFibre M.transferData.baseModelOverTargetPrime.structureMorphism :=
  ICMGeometry.genericFibreMap (descendedCoverMorphism M) (descendedCoverMorphism_over M)

/-- **The reduction of the remaining geometric input to the generic fibre.**

If a finite family of elements of the corrected compact open subgroup has graph
sections covering the fibre square of the *generic* cover morphism, then the
integral graph sections cover the integral fibre square, which is
`DeckTorsorCovering`. -/
theorem deckTorsorCovering_of_generic_graphs_cover {iota : Type} [Finite iota]
    (g : iota → (Y.va3HCorrected).stabilizer)
    (hg : ∀ i, g i ∈ (Y.va3HCorrected).compactOpen.toSubgroup)
    (hgen : ∀ w : (pullback (genericCoverMorphism M) (genericCoverMorphism M) : Scheme.{0}),
      ∃ i, w ∈ Set.range (torsorGraph (genericCoverMorphism M)
        (ICMGeometry.genericFibreMap (((correctedStabilizerAction M Y) (g i)).toHom)
          (FiniteLevel.AutOver.toHom_over ((correctedStabilizerAction M Y) (g i))))
        (genericFibreMap_invariant (descendedCoverMorphism M) (descendedCoverMorphism_over M)
          _ (descendedCoverMorphism_invariant M Y (g i) (hg i))
          (FiniteLevel.AutOver.toHom_over ((correctedStabilizerAction M Y) (g i))))).base) :
    DeckTorsorCovering M Y := by
  haveI : IsIntegralHom (descendedCoverMorphism M) := integral_descendedCoverMorphism M
  haveI : IsAffineHom (descendedCoverMorphism M) := inferInstance
  refine ⟨fun z => ?_⟩
  obtain ⟨i, hi⟩ :=
    graphs_cover_of_generic_graphs_cover (descendedCoverMorphism M)
      (descendedCoverMorphism_over M)
      (fun i => ((correctedStabilizerAction M Y) (g i)).toHom)
      (fun i => by
        show IsIso ((correctedStabilizerAction M Y) (g i)).toHom
        rw [← FiniteLevel.AutOver.toIso_hom ((correctedStabilizerAction M Y) (g i))]
        infer_instance)
      (fun i => descendedCoverMorphism_invariant M Y (g i) (hg i))
      (fun i => FiniteLevel.AutOver.toHom_over ((correctedStabilizerAction M Y) (g i)))
      (M.va3Q.descendedComponent_smooth
        (M.va3SourceIntegralComponentI.galoisComponentDescentDatum
          M.va3SourceExtensionDataA M.va3K))
      (etale_descendedCoverMorphism M) inferInstance hgen z
  exact ⟨g i, hg i, hi⟩

end ActualModularProductionInput

end StandardModularActualProduction

end VasiuICM

/-! ## Soundness check -/

#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.deckTorsorCovering_of_generic_graphs_cover
