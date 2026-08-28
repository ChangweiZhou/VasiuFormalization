import RequestProject.Conditional.VasiuAE3ActualSourceData
import RequestProject.MoonenClaim592Core

/-!
# Legacy combined Claim 5.9.2 endpoint from the corrected-AE.3 package

The public endpoints in this file are retained for compatibility.  Prompt-4
deconflation removes every fraction-field field from
`VasiuAE3ActualSourceData`; the remaining `S.embeddingClosure` argument is the
separately classified §4.3.7(3) auxiliary.  Consequently these endpoints are
legacy combined statements pending the Prompt-8 reduced-base replacement.
-/

namespace VasiuICM

universe u

variable (D : VasiuAE3ActualSourceData)
variable (O : ∀ i j, AE3ActualPairwiseOverlap D i j)
variable (E : ∀ i j, AE3ActualTypedCaseEvidence (O i j))
variable (C : AE3CoordinateOverlapIsomorphismTheorem D O E)
variable (T : AE3ActualTripleCocycleTheorem D O E C)
variable (S : VasiuAE3ActualStandardDescentTheorems D O E C T)

/-- The actual overlap objects for the source-indexed typed AE.3 case
evidence, packaged in the generic corrected-overlap format. -/
def vasiuAE3ActualTypedOverlapObjects : AE3OverlapObjects where
  Overlap := D.Index × D.Index
  Ambient := fun o => (O o.1 o.2).ambientGroup.ClosedSubgroup
  leftGroup := fun o => (O o.1 o.2).leftGroup
  rightGroup := fun o => (O o.1 o.2).rightGroup

/-- Source-typed case evidence identifies every actual pairwise overlap
object in the generic corrected-overlap format. -/
theorem vasiuAE3ActualTypedOverlapIdentified
    (E : ∀ i j, AE3ActualTypedCaseEvidence (O i j)) :
    (vasiuAE3ActualTypedOverlapObjects D O).Identified := by
  intro o
  exact (E o.1 o.2).fullOverlapEquality

/-- The corrected-overlap evidence induced by actual source-typed AE.3 case
evidence.  The diagram-level semisimple branch is unreachable here because the
source-typed case split has already produced the full overlap equality on each
pair. -/
def vasiuAE3ActualTypedCorrectedOverlapEvidence
    (E : ∀ i j, AE3ActualTypedCaseEvidence (O i j)) :
    AE3CorrectedOverlapEvidence .pLieRecoverableTorus where
  objects := vasiuAE3ActualTypedOverlapObjects D O
  easyIdentification := fun _ => vasiuAE3ActualTypedOverlapIdentified D O E
  semisimpleEvidence := fun h => absurd h (by decide)

/-- **Adapter used in corrected AE.3 (source case analysis to descent).**  It
constructs `AE3CorrectedGlobalClosureData` from the actual typed overlap
outputs.  The overlap objects are the actual pairwise pulled-back closure
groups — closed subgroups of an actual ambient affine group over `D.R`, no
longer subsets of a bare type — and the identification is their literal
equality, supplied by the typed
case evidence `AE3ActualTypedCaseEvidence.fullOverlapEquality`; effectivity,
smooth/reductive descent, and closure identification come only from the
explicitly named standard theorem package.

The diagram-level `case` is recorded as `pLieRecoverableTorus` because the
typed source evidence already delivers the full overlap equality directly, per
overlap; the diagram-level semisimple branch (which would re-derive it from
reduced-group and torus-Lie equalities through the SGA 3 thickening interface)
is therefore unreachable here and is discharged by `absurd`. -/
def vasiuAE3CorrectedGlobalClosureData :
    AE3CorrectedGlobalClosureData
      (vasiuAE3FiniteAffineAmalgamDiagram D O E C T) where
  case := .pLieRecoverableTorus
  overlapEvidence := vasiuAE3ActualTypedCorrectedOverlapEvidence D O E
  localData_of_overlap := fun _ => S.localData
  effectivity_of_overlap := fun _ => S.effectivity
  descent_of_overlap := fun _ => S.smoothReductiveDescent
  embeddingClosure_of_overlap := fun _ => S.embeddingClosure

/-- **Legacy combined corrected-AE.3 / §4.3.7 theorem.**  Relative to the named
SGA 3 and affine-descent interfaces, the effectivized affine group is smooth
and reductive; the final contracted-ideal equality comes from the separately
supplied integral-domain auxiliary. -/
theorem vasiu_corrected_AE3_reductive_closure :
    AE3CorrectedReductiveClosure
      (vasiuAE3FiniteAffineAmalgamDiagram D O E C T)
      (vasiuAE3CorrectedGlobalClosureData D O E C T S) := by
  exact ae3_corrected_reductiveClosure _ _

/-- **Legacy combined Moonen Claim 5.9.2 interface.**  The corrected overlap
and descent objects are source-indexed; its final fraction-field closure
conjunct is the demoted §4.3.7 auxiliary and will be split in Prompt 8. -/
theorem moonen_claim_5_9_2_from_actual_corrected_source :
    MoonenClaim592Corrected
      (vasiuAE3FiniteAffineAmalgamDiagram D O E C T)
      (vasiuAE3CorrectedGlobalClosureData D O E C T S) := by
  exact moonen_claim_5_9_2_corrected _ _

end VasiuICM

#print axioms VasiuICM.vasiu_corrected_AE3_reductive_closure
#print axioms VasiuICM.moonen_claim_5_9_2_from_actual_corrected_source
