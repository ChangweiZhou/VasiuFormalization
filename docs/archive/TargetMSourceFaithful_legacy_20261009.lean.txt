import RequestProject.Vasiu.TargetMSpine
import RequestProject.Conditional.FiniteLevelOfICM

/-!
# The Target-M conclusion with the extension property on the all-level object

Audit item 1 of `docs/HOSTILE_AUDIT_AND_SOURCE_CHECK_2026-09-22.md`: `TargetMConclusion`
applies `ModelGeometryBoundary.IsIntegralCanonicalModel` to a **finite-level** scheme
`M₂` (at `targetFiniteAdelicLevel`).  That predicate bundles the extension property with
Mathlib `Smooth`, and the extension property fails at every finite level of a
non-compact modular curve (`StandardModularLevelThreeNoExtensionProperty`).  So
`TargetMConclusion` is false for the real modular target, and nothing can instantiate
the M1 endpoint with real data.

`TargetMConclusionSourceFaithful` is the corrected statement: `M₂` is the finite level
`H_{2p}` of an integral canonical model (`ModelGeometryBoundary.IsFiniteLevelOfICM`) —
smooth, generically identified, and covered pro-étale by an all-level object with the
extension property.  It is implied by the old conclusion
(`TargetMConclusion.toSourceFaithful`), and it is what
`gst_8_2_4_preabelian_transfer_sourceFaithful` proves from the corrected transfer theorem
(`targetMSpine_sourceFaithful_of_transfer`).

The spine inputs (`CorrectedPreabelianTransferData`) still carry the finite-level base and
cover ICM fields; retyping them is the next step (see `FiniteLevelOfICM`).
-/

namespace VasiuICM

universe v

open CategoryTheory AlgebraicGeometry

variable {p : ℕ} {hp : p.Prime} {R : TargetMResidualBoundary.{v}}
  {B : ModelGeometryBoundary.{v} R.shimuraDatum}

/-- **The finite-adelic-level Target-M conclusion, source-faithful form.**

As `TargetMConclusion`, except that the final two clauses
`B.IsIntegralCanonicalModel … M₂ ∧ Smooth M₂.structureMorphism` are replaced by
`B.IsFiniteLevelOfICM … M₂`: `M₂` is smooth with a generic identification, and a pro-étale
all-level object over it carries the extension property ([Va3, 3.2.3 1), 2), 3)];
GST 8.2.3–8.2.4). -/
abbrev TargetMConclusionSourceFaithful (I : TargetMSpineInput p hp R B) : Prop :=
  (R.shimuraDatum.reflexField I.data.hodgeCover.coverDatum).field ≤
      (R.shimuraDatum.reflexField I.data.targetDatum).field ∧
    ∃ (M₂ : IntegralModelScheme I.data.targetPrime.localRing) (U : Scheme.{0})
      (i : U ⟶ I.data.baseModelOverTargetPrime.carrier)
      (n : M₂.carrier ⟶ U)
      (g : GenericToModelMap I.data.targetGenericShimuraVariety.carrier
        I.data.baseModelOverTargetPrime.carrier),
      IsOpenImmersion i ∧ IsClosedImmersion i ∧
        ProEtale.IsVasiuProEtaleCover n ∧
        SchemeNormalization.IsNormalizationOfIn g.hom (n ≫ i) ∧
        B.IsFiniteLevelOfICM I.data.targetGroup
          I.data.targetFiniteAdelicLevel I.data.targetDatum
          (R.shimuraDatum.reflexField I.data.targetDatum) I.data.targetPrime M₂

/-- The old (single-object) conclusion implies the source-faithful one. -/
theorem TargetMConclusion.toSourceFaithful {I : TargetMSpineInput p hp R B}
    (h : TargetMConclusion I) : TargetMConclusionSourceFaithful I := by
  obtain ⟨hle, M₂, U, i, n, g, hopen, hclosed, hpro, hnorm, hicm, -⟩ := h
  exact ⟨hle, M₂, U, i, n, g, hopen, hclosed, hpro, hnorm,
    ModelGeometryBoundary.IsIntegralCanonicalModel.toIsFiniteLevelOfICM hicm⟩

/-- **The source-faithful Target-M edge from the corrected transfer theorem.**  This is
the endpoint whose conclusion real Shimura data can satisfy; it is conditional on the
spine data and on the corrected Va3 6.2.3 transfer theorem. -/
theorem targetMSpine_sourceFaithful_of_transfer (I : TargetMSpineInput p hp R B)
    (Tr : Va3Lemma623SourceFaithfulTransferTheorem I.data) :
    TargetMConclusionSourceFaithful I :=
  gst_8_2_4_preabelian_transfer_sourceFaithful I.data Tr

/-- The existing spine, read through the corrected conclusion. -/
theorem targetMSpine_sourceFaithful (I : TargetMSpineInput p hp R B) :
    TargetMConclusionSourceFaithful I :=
  (targetMSpine I).toSourceFaithful

end VasiuICM
