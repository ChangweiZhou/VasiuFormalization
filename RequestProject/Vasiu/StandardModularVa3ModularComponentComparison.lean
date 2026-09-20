import RequestProject.Vasiu.Va3TrivialGaloisComponentComparisonAtK0
import RequestProject.Vasiu.StandardModularFixedBoundaryComponentVacuity
import RequestProject.Vasiu.StandardModularVa3GeometricBase
import RequestProject.Vasiu.StandardModularFixedModelBoundary

/-!
# Va3 6.2.3's field `C` at the fixed modular boundary, with the clause at `K₀`

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3, line 4712.
* `Va3_src/Va3_2003.tex`, line 664: `K₀ = W(𝔽)[1/p]`.

`M1Production.fixedModularVa3GenericComponentComparison` produced Va3's
component-comparison package from a caller-selected component *plus* geometric
connectedness of that component over the target reflex field.
`StandardModularFixedBoundaryComponentVacuity` shows that the second input is
unsatisfiable at the modular indices, so that producer is vacuous.  This module
replaces it.

* `connectedSpace_Spec_of_isDomain`, `connectedSpace_modularGenericShimuraVariety`
  — every generic Shimura variety of the fixed modular boundary is connected:
  at the modular reflex prime because the fine level-three coordinate ring is a
  domain, and at every other index because the value there is the spectrum of a
  field.
* `modularGenericCanonicalComponent`, `modularTargetCanonicalComponent` — Va3's
  choice of a connected component is therefore *not* a caller parameter at the
  fixed boundary: the generic object is connected, so it has exactly one
  component, namely the whole scheme.  In particular that component is the one
  containing the standard Hodge/CM base point
  (`StandardModularLevelThreeGenericComponent.cmSchemePoint`).
* `modularVa3ComponentComparisonAtK0` — the resulting producer of the field `C`.
  Its comparison base is Va3's own `K₀ = Frac(W(𝔽̄_p))`, supplied internally.

**What remains.**  The producer still takes exactly two inputs, and they are
Va3's own Shimura-theoretic content, not formal bookkeeping:

1. `coverComponent` together with `comparison` — the matching connected
   component on the Hodge-cover side and the isomorphism with the target
   component induced by the finite Shimura morphism `Sh(G₂,X₂) → Sh(G₁,X₁)`;
2. `hK0` — the literal source clause *"each connected component of
   `Sh_{H₁}(G₁,X₁)_{E(G₂,X₂)} K₀` is geometrically connected over `K₀`"*.

Neither is supplied here, and deliberately so.  Input 1 must *not* be
manufactured from `M1Production.genericComparisonOverExtension_isIso_of_fixedBoundary`:
that isomorphism exists only because the level-blind fixed boundary attaches the
same scheme to the Hodge-cover, adjoint and toric-target indices, which
`StandardModularFixedBoundaryLevelAudit` records as a specification defect.
Input 2 is proved in this repository for the fine level-three base
(`StandardModularVa3K0ComponentConnectedness.geometrically_connectedSpace_component_baseChange_K0`),
but transporting it to this exact index requires identifying
`Va3FiniteGaloisBase.coverGenericOverExtension` with the fine level-three base
over `K₀`, which is not done here.

Accordingly the field `C` of `Va3Lemma623SourceData` is *not* claimed to be
proved at the modular indices.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

open CategoryTheory AlgebraicGeometry

namespace VasiuICM
namespace StandardModularFixedModelBoundary

open ModularCurveLiteralSemantics StandardModularLevelThreeGenericScheme
open StandardModularLevelThreeGenericComponent

/-! ## Every generic object of the fixed modular boundary is connected -/

/-- **The spectrum of a domain is a connected scheme.** -/
theorem connectedSpace_Spec_of_isDomain (R : Type) [CommRing R] [IsDomain R] :
    ConnectedSpace (Spec (CommRingCat.of R)) := by
  have : IrreducibleSpace (PrimeSpectrum R) := inferInstance
  infer_instance

variable (p : ℕ) (hp : p.Prime)

/-- **Every generic Shimura variety of the fixed modular boundary is
connected.**

At the fixed modular reflex prime the value is the fine level-three modular
scheme, whose coordinate ring is a domain
(`StandardModularFineLevelThreeIrreducible.instIsDomainCoordinateRing`); at every
other index the value is the arithmetic generic base, the spectrum of a field. -/
theorem connectedSpace_modularGenericShimuraVariety
    (E : ReflexNumberField) (w : ReflexPrimeDatum E) :
    ConnectedSpace (modularGenericShimuraVariety p hp E w).carrier := by
  classical
  by_cases h : E = boundary.reflexField (.adjoint) ∧ HEq w (basePrime p hp)
  · obtain ⟨h1, h2⟩ := h
    subst h1
    cases h2
    rw [modularGenericShimuraVariety_base]
    exact StandardModularLevelThreeGenericComponent.connectedSpace_levelThreeScheme
  · rw [modularGenericShimuraVariety, dif_neg h]
    exact connectedSpace_Spec_of_isDomain (FractionRing w.localRing)

/-- **Va3's chosen connected component at the fixed modular boundary,
implemented canonically.**

Informal source: Va3, Lemma 6.2.3, line 4712, *"let `C` be a connected component
of ..."*.  At the fixed boundary the generic object is connected, so it has
exactly one connected component, namely the whole scheme; in particular the
component containing the standard Hodge/CM base point.  No caller parameter is
involved. -/
def modularGenericCanonicalComponent (E : ReflexNumberField) (w : ReflexPrimeDatum E) :
    SchemeConnectedComponent (modularGenericShimuraVariety p hp E w).carrier :=
  letI := connectedSpace_modularGenericShimuraVariety p hp E w
  wholeSchemeComponent _ (Classical.arbitrary _)

@[simp] theorem modularGenericCanonicalComponent_inclusion
    (E : ReflexNumberField) (w : ReflexPrimeDatum E) :
    (modularGenericCanonicalComponent p hp E w).inclusion = 𝟙 _ := rfl

/-! ## The producer of Va3's field `C` at the modular indices -/

variable {p hp}
variable [hpf : Fact p.Prime] {Lb : GoodEmbeddingBoundary}

/-- Va3's chosen component of the *target* generic Shimura variety of a modular
transfer datum over the fixed boundary, taken canonically. -/
def modularTargetCanonicalComponent
    (D : CorrectedPreabelianTransferData p hp boundary Lb
      (modularModelGeometryBoundary p hp)) :
    SchemeConnectedComponent D.targetGenericShimuraVariety.carrier :=
  modularGenericCanonicalComponent p hp _ _

/-- **Va3 Lemma 6.2.3's field `C` at the fixed modular boundary, with the
geometric-connectedness clause taken at `K₀`.**

Compared with `M1Production.fixedModularVa3GenericComponentComparison`, the
caller-selected component is gone (it is now the canonical whole-scheme
component of a connected generic object), the unsatisfiable `ℚ`-level geometric
connectedness hypothesis is gone, and the comparison base is supplied
internally as Va3's `K₀ = Frac(W(𝔽̄_p))`.  The two remaining inputs are exactly
Va3's own content: the matching component on the Hodge-cover side with its
comparison isomorphism, and the source's `K₀`-level clause. -/
def modularVa3ComponentComparisonAtK0
    (D : CorrectedPreabelianTransferData p hp boundary Lb
      (modularModelGeometryBoundary p hp))
    (hbase : D.basePrime = basePrime p hp)
    (coverComponent : SchemeConnectedComponent
      (Va3FiniteGaloisBase.coverGenericOverExtension (D := D)
        (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase D)))
    (comparison : SchemeConnectedComponentIsoAlong
      (Va3FiniteGaloisBase.genericComparisonOverExtension (D := D)
        (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase D))
      (trivialGaloisTargetComponent (modularTargetCanonicalComponent D)) coverComponent)
    (hK0 : ∀ Z : SchemeConnectedComponent
        ((StandardModularVa3ComparisonBase.targetComparisonBase D hbase).pullbackAlong
          (coverComponent.inclusion ≫
            Va3FiniteGaloisBase.coverGenericOverExtensionStruct (D := D)
              (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase D))),
      geometrically (fun X : Scheme.{0} => ConnectedSpace X)
        (Z.inclusion ≫
          (StandardModularVa3ComparisonBase.targetComparisonBase D hbase).structMap
            (coverComponent.inclusion ≫
              Va3FiniteGaloisBase.coverGenericOverExtensionStruct (D := D)
                (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase D)))) :
    Va3GenericComponentComparison D
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase D) :=
  Va3GenericComponentComparison.ofTrivialGaloisBaseAtK0
    (modularTargetCanonicalComponent D) coverComponent comparison
    (StandardModularVa3ComparisonBase.targetComparisonBase D hbase) hK0

end StandardModularFixedModelBoundary
end VasiuICM
