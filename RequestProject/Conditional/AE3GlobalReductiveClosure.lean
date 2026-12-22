import RequestProject.Conditional.AffineAmalgamatedGroup
import RequestProject.Conditional.AE3AUTssSpecialFibre
import RequestProject.Conditional.AE3TorusLieCongruence

/-!
# Legacy mixed AE.3 / §4.3.7 global closure endpoint

Case-specific overlap evidence is converted into the overlap identifications of
the actual finite affine diagram.  Consequently the affine-group effectivity,
smoothness, reductivity, and closure conclusions cannot be instantiated without
that evidence.

Prompt-4 scope correction: the smooth/reductive amalgamation is corrected-AE.3
§4.3.6 content, while the final fraction-field contracted-ideal conjunct is the
standalone §4.3.7(3) auxiliary.  This legacy combined endpoint remains proved
for compatibility, but is demoted pending Prompt 8, which will expose the
reduced-base amalgamation conclusion without the auxiliary conjunct.
-/

namespace VasiuICM

universe uO uLG uAmb

/-- The three corrected cases in Vasiu's corrected AE.3. -/
inductive AE3CorrectedCase : Type
  | pLieRecoverableTorus
  | equalCharacteristicZero
  | semisimpleOddAUTss
  deriving DecidableEq

/-- **The actual objects to be identified over the overlaps of the corrected
AE.3 cover.**  For each overlap there is an ambient type of represented
subobjects together with the two closure groups pulled back from the two sides.
Only objects are recorded here; no equality and no proposition is a field. -/
structure AE3OverlapObjects where
  Overlap : Type uO
  Ambient : Overlap → Type uO
  leftGroup : (o : Overlap) → Ambient o
  rightGroup : (o : Overlap) → Ambient o

/-- **The corrected AE.3 overlap identification.**  Its meaning is fixed: at
every overlap the two pulled-back groups are literally equal.  It is a genuine
proposition about the supplied objects and can fail. -/
def AE3OverlapObjects.Identified (X : AE3OverlapObjects) : Prop :=
  ∀ o, X.leftGroup o = X.rightGroup o

/-- **Semisimple odd-`AUT^{ss}` branch evidence of corrected AE.3.**  The two
equalities are exactly the conclusions of
`ae3_reducedOverlap_groups_equal_from_AUTss` (reduced closed subgroups agree)
and `ae3_torusLie_equal_over_nilpotent_overlap_actual` (torus Lie algebras
agree).  They are converted into the full overlap identification by the named
SGA 3 nilpotent-thickening theorem interface, which is the only unformalized
input of this branch. -/
structure AE3SemisimpleBranchEvidence (X : AE3OverlapObjects) where
  /-- Ambient type of reduced closed subgroups over each overlap. -/
  ReducedAmbient : X.Overlap → Type uO
  reducedLeft : (o : X.Overlap) → ReducedAmbient o
  reducedRight : (o : X.Overlap) → ReducedAmbient o
  /-- Conclusion of `ae3_reducedOverlap_groups_equal_from_AUTss`. -/
  reducedEquality : ∀ o, reducedLeft o = reducedRight o
  /-- Ambient type of torus Lie algebras over each overlap. -/
  LieAmbient : X.Overlap → Type uO
  torusLieLeft : (o : X.Overlap) → LieAmbient o
  torusLieRight : (o : X.Overlap) → LieAmbient o
  /-- Conclusion of `ae3_torusLie_equal_over_nilpotent_overlap_actual`. -/
  torusLieEquality : ∀ o, torusLieLeft o = torusLieRight o
  thickeningTheoremName : String :=
    "SGA 3: a reductive group over a nilpotent thickening is recovered from its reduced group and torus-Lie data"
  /-- The named external theorem, indexed by the actual objects above. -/
  thickeningTheorem :
    (∀ o, reducedLeft o = reducedRight o) →
      (∀ o, torusLieLeft o = torusLieRight o) → X.Identified

/-- **Corrected AE.3 case evidence.**  Each branch produces the *same* fixed
proposition `objects.Identified`; neither the proposition nor its meaning is
chosen by the caller. -/
structure AE3CorrectedOverlapEvidence (case : AE3CorrectedCase) where
  objects : AE3OverlapObjects
  /-- `p`-Lie recoverable and equal-characteristic-zero branches. -/
  easyIdentification : case ≠ .semisimpleOddAUTss → objects.Identified
  /-- Semisimple odd-`AUT^{ss}` branch. -/
  semisimpleEvidence :
    case = .semisimpleOddAUTss → AE3SemisimpleBranchEvidence objects

/-- Every corrected branch supplies the overlap identification needed by
descent. -/
theorem AE3CorrectedOverlapEvidence.compatible
    {case : AE3CorrectedCase} (O : AE3CorrectedOverlapEvidence case) :
    O.objects.Identified := by
  by_cases h : case = .semisimpleOddAUTss
  · exact (O.semisimpleEvidence h).thickeningTheorem
      (O.semisimpleEvidence h).reducedEquality
      (O.semisimpleEvidence h).torusLieEquality
  · exact O.easyIdentification h

/-- Complete corrected global package.  The actual local descent diagram and
its effectivization are functions of the proved case-specific overlap
compatibility, making `overlapEvidence` load-bearing. -/
structure AE3CorrectedGlobalClosureData (D : FiniteAffineAmalgamDiagram) where
  case : AE3CorrectedCase
  overlapEvidence : AE3CorrectedOverlapEvidence case
  -- Lean 4.31: name the group universes, which are no longer inferred for fields.
  localData_of_overlap : overlapEvidence.objects.Identified →
    FiniteAffineAmalgamDiagram.LocalAffineGroupDescentData.{uLG} D
  effectivity_of_overlap :
    (h : overlapEvidence.objects.Identified) →
      FiniteAffineAmalgamDiagram.AffineGroupDescentEffectivity D (localData_of_overlap h)
  descent_of_overlap :
    (h : overlapEvidence.objects.Identified) →
      D.QuotientCoverDescentTheorems (localData_of_overlap h)
        (effectivity_of_overlap h)
  embeddingClosure_of_overlap :
    (h : overlapEvidence.objects.Identified) →
      FiniteAffineAmalgamDiagram.AmalgamatedEmbeddingClosureData.{_, uAmb} D (localData_of_overlap h)
        (effectivity_of_overlap h)

/-- The concrete corrected reductive-closure proposition for a package: the
actual effectivized affine group is smooth and reductive and, as an actual
closed subgroup of the ambient affine group, **is** the schematic closure of its
generic fibre.  After the public AE.3 schematic-closure migration the last
conjunct is an equality of an actual Hopf ideal with the actual contracted ideal
`O(ambient) ∩ J`, not an equality of two bare subsets of a bare type. -/
def AE3CorrectedReductiveClosure (D : FiniteAffineAmalgamDiagram)
    (C : AE3CorrectedGlobalClosureData D) : Prop :=
  let h := C.overlapEvidence.compatible
  let E := C.effectivity_of_overlap h
  let S := C.descent_of_overlap h
  let X := C.embeddingClosure_of_overlap h
  E.DescendedAffineGroup.IsSmooth ∧
    S.IsReductiveAffineGroup E.DescendedAffineGroup ∧
      X.descendedIdeal.toIdeal = X.closureInput.contractedIdeal

/-- **Legacy combined AE.3 / §4.3.7 endpoint.**  Its first line consumes
`overlapEvidence`; removing that field makes construction of every subsequent
object impossible.  The third conjunct is the separately classified
integral-domain fraction-field closure theorem, not a source claim about the
reduced §4.3.6 descent base. -/
theorem ae3_corrected_reductiveClosure
    (D : FiniteAffineAmalgamDiagram) (C : AE3CorrectedGlobalClosureData D) :
    AE3CorrectedReductiveClosure D C := by
  let h := C.overlapEvidence.compatible
  let L := C.localData_of_overlap h
  let E := C.effectivity_of_overlap h
  let S := C.descent_of_overlap h
  let X := C.embeddingClosure_of_overlap h
  change E.DescendedAffineGroup.IsSmooth ∧
    S.IsReductiveAffineGroup E.DescendedAffineGroup ∧
      X.descendedIdeal.toIdeal = X.closureInput.contractedIdeal
  obtain ⟨hs, hr⟩ := D.descendedAffineGroup_smooth_reductive L E S
  exact ⟨hs, hr, X.amalgamatedGroup_eq_schematicClosure⟩

end VasiuICM

#print axioms VasiuICM.AE3CorrectedOverlapEvidence.compatible
#print axioms VasiuICM.ae3_corrected_reductiveClosure
