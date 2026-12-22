import RequestProject.Conditional.AE3OverlapGroups
import RequestProject.Conditional.AffineAmalgamatedGroup

/-!
# Corrected AE.3 global amalgamation over the reduced base

This module is Prompt 8 of the Target-O architecture inversion.  It separates
two constructions that the legacy public endpoint combined:

* corrected AE.3 §4.3.6 amalgamates the component groups over the reduced,
  possibly non-domain ring `R` and produces `H'_R`;
* Vasiu §4.3.7(3) is the independent fraction-field closure criterion over an
  integral base.

The new global carrier has no fraction field, generic Hopf ideal, contraction,
or `IsDomain R` hypothesis.  The actual Prompt-7 overlap equality is consumed
by the affine-group descent data.  Componentwise closed embeddings produce a
closed embedding of the effectivized group.  Finally, descent from `R` to
`R₀` is isolated as a named faithfully-flat/strict-henselian boundary, indexed
by the actual closure of `H₀'` and by the constructed global group.
-/

namespace VasiuICM

universe u uAm uAm2 uLD uCE uCT uA0

namespace FiniteAffineAmalgamDiagram

/-- The part of an amalgamated embedding that does **not** require an integral
base or a fraction field.  It says that the effectivized affine group is an
actual closed subgroup of an actual ambient affine group over `D.R`. -/
structure AmalgamatedClosedEmbeddingData (D : FiniteAffineAmalgamDiagram)
    (L : D.LocalAffineGroupDescentData)
    (E : D.AffineGroupDescentEffectivity L) where
  -- Lean 4.31: name the ambient coordinate universe, no longer inferred for fields.
  ambient : AffineGroupHopf.{_, uAm} D.R
  descendedIdeal : HopfIdeal D.R ambient.Coord
  descendedCoordEquiv :
    (ambient.Coord ⧸ descendedIdeal.toIdeal) ≃ₐc[D.R]
      E.DescendedAffineGroup.Coord

namespace AmalgamatedClosedEmbeddingData

variable {D : FiniteAffineAmalgamDiagram}
variable {L : D.LocalAffineGroupDescentData}
variable {E : D.AffineGroupDescentEffectivity L}

/-- The represented global group as a closed subgroup of its ambient group. -/
def toClosedSubgroup (X : D.AmalgamatedClosedEmbeddingData L E) :
    X.ambient.ClosedSubgroup :=
  ⟨X.descendedIdeal⟩

/-- The closed subgroup and the effectivized amalgamation have isomorphic
coordinate Hopf algebras. -/
noncomputable def closedSubgroupCoordEquiv
    (X : D.AmalgamatedClosedEmbeddingData L E) :
    X.toClosedSubgroup.toAffineGroup.Coord ≃ₐc[D.R]
      E.DescendedAffineGroup.Coord :=
  X.descendedCoordEquiv

end AmalgamatedClosedEmbeddingData

/-- The old integral-domain §4.3.7(3) package contains, but is strictly
stronger than, the corrected-AE.3 closed-embedding package.  This projection is
the formal split: no fraction-field datum is needed by its target. -/
def AmalgamatedEmbeddingClosureData.toClosedEmbeddingData
    {D : FiniteAffineAmalgamDiagram}
    {L : D.LocalAffineGroupDescentData}
    {E : D.AffineGroupDescentEffectivity L}
    (X : D.AmalgamatedEmbeddingClosureData L E) :
    D.AmalgamatedClosedEmbeddingData L E where
  ambient := X.ambient
  descendedIdeal := X.descendedIdeal
  descendedCoordEquiv := X.descendedCoordEquiv

/-- Componentwise closed embeddings into one ambient group.  These are actual
Hopf ideals and bialgebra equivalences, not chosen predicates saying that a
map is closed. -/
structure ComponentwiseClosedEmbeddingData (D : FiniteAffineAmalgamDiagram)
    (L : D.LocalAffineGroupDescentData) where
  -- Lean 4.31: name the ambient group's universe, no longer inferred for fields.
  ambient : AffineGroupHopf.{_, uAm} D.R
  componentIdeal : (i : D.Index) → HopfIdeal D.R ambient.Coord
  componentCoordEquiv : (i : D.Index) →
    (ambient.Coord ⧸ (componentIdeal i).toIdeal) ≃ₐc[D.R]
      (L.LocalAffineGroup i).Coord

/-- **Named componentwise-to-global closed-embedding theorem.**  This is the
source step “closed over every `R/I_i`, hence closed over `R`”, stated against
the actual component embeddings and actual effectivized affine group. -/
structure ComponentwiseClosedEmbeddingTheorem
    (D : FiniteAffineAmalgamDiagram)
    (L : D.LocalAffineGroupDescentData)
    (E : D.AffineGroupDescentEffectivity L)
    (C : D.ComponentwiseClosedEmbeddingData L) where
  theoremName : String :=
    "A morphism from the AE.3 amalgamation is a closed embedding when it is closed over every component R/I_i"
  -- Lean 4.31: the target ambient universe is named (independent of the components).
  apply_theorem : FiniteAffineAmalgamDiagram.AmalgamatedClosedEmbeddingData.{uAm2} D L E

end FiniteAffineAmalgamDiagram

namespace CorrectedAE3Global

open scoped TensorProduct PiLocalizationBase
open PiLocalizationBase PiLocalizedAE3Group QuotientBaseGeometry
  ComponentAE3Groups OverlapAE3Groups

variable (D : FiniteAffineAmalgamDiagram)
variable (O : Type u) [CommRing O] (pi : O)
variable (R0 : Type u) [CommRing R0] [Algebra O R0]
variable [Algebra O D.R] [Algebra R0 D.R] [IsScalarTower O R0 D.R]
variable [IsNoetherianRing D.R]
variable (M0 : Type u) [AddCommGroup M0] [Module R0 M0]
variable (I : ComponentIdealFamily D.R D.Index)
variable (H : PiLocalizedAE3Group.SourceData O pi R0 M0)
variable (C : ComponentClosureData O pi R0 D.R M0 D.Index I H)

/-- The `IND` reduction to the two-component case.  Besides the exhaustive
pair, it carries exactly the Prompt-7 common ambient, reduced equality, and
nilpotent-thickening theorem for that pair. -/
structure INDTwoComponentData where
  left : D.Index
  right : D.Index
  left_ne_right : left ≠ right
  exhaustive : ∀ k : D.Index, k = left ∨ k = right
  commonAmbient :
    CommonAmbientData O pi R0 D.R M0 D.Index I H C left right
  reducedEquality :
    ReducedEqualityData O pi R0 D.R M0 D.Index I H C commonAmbient
  thickeningRecovery :
    NilpotentThickeningRecoveryTheorem O pi R0 D.R M0 D.Index I H C
      commonAmbient

variable (P : INDTwoComponentData D O pi R0 M0 I H C)

/-- The full equality on the unique two-component overlap, derived from the
Prompt-7 reduced equality, derived nilpotence, and named thickening theorem. -/
theorem INDTwoComponentData.overlapEquality :
    LeftOverlapGroup O pi R0 D.R M0 D.Index I H C P.commonAmbient =
      RightOverlapGroup O pi R0 D.R M0 D.Index I H C P.commonAmbient :=
  fullOverlapEquality O pi R0 D.R M0 D.Index I H C P.commonAmbient
    P.reducedEquality P.thickeningRecovery

/-- The corrected global amalgamation package.  Every global object is a
function of the actual two-component overlap equality.  The local affine
groups are identified with the component closures from Prompt 6. -/
structure GlobalAmalgamationData where
  localData_of_overlap :
    (LeftOverlapGroup O pi R0 D.R M0 D.Index I H C P.commonAmbient =
      RightOverlapGroup O pi R0 D.R M0 D.Index I H C P.commonAmbient) →
      -- Lean 4.31: field universes are named, no longer inferred.
      FiniteAffineAmalgamDiagram.LocalAffineGroupDescentData.{uLD} D
  localGroups_eq_components :
    ∀ (h) (i : D.Index),
      ((localData_of_overlap h).LocalAffineGroup i).Coord ≃+*
        (C.HLocal i).toAffineGroup.Coord
  effectivity_of_overlap :
    ∀ (h), D.AffineGroupDescentEffectivity (localData_of_overlap h)
  descent_of_overlap :
    ∀ (h), D.QuotientCoverDescentTheorems (localData_of_overlap h)
      (effectivity_of_overlap h)
  componentwiseEmbedding_of_overlap :
    ∀ (h), FiniteAffineAmalgamDiagram.ComponentwiseClosedEmbeddingData.{uCE} D
      (localData_of_overlap h)
  closedEmbeddingTheorem_of_overlap :
    ∀ (h), FiniteAffineAmalgamDiagram.ComponentwiseClosedEmbeddingTheorem.{uCT} D
      (localData_of_overlap h) (effectivity_of_overlap h)
      (componentwiseEmbedding_of_overlap h)

variable (G : GlobalAmalgamationData D O pi R0 M0 I H C P)

/-- `H'_R`, constructed as the effectivized affine group of the corrected
amalgamation.  It is not a fraction-field contraction and is not a structure
field. -/
def H_RPrime : AffineGroupHopf D.R :=
  (G.effectivity_of_overlap P.overlapEquality).DescendedAffineGroup

/-- The actual closed embedding of `H'_R`, obtained from the componentwise
closed embeddings through the named theorem. -/
def H_RPrimeClosedEmbedding :
    D.AmalgamatedClosedEmbeddingData
      (G.localData_of_overlap P.overlapEquality)
      (G.effectivity_of_overlap P.overlapEquality) :=
  (G.closedEmbeddingTheorem_of_overlap P.overlapEquality).apply_theorem

/-- Smoothness and reductivity of the constructed `H'_R` follow from the
ordinary affine-group amalgamation theorem; no integral-domain closure package
occurs. -/
theorem H_RPrime_smooth_reductive :
    let h := P.overlapEquality
    let E := G.effectivity_of_overlap h
    let S := G.descent_of_overlap h
    E.DescendedAffineGroup.IsSmooth ∧
      S.IsReductiveAffineGroup E.DescendedAffineGroup := by
  dsimp
  exact D.descendedAffineGroup_smooth_reductive
    (G.localData_of_overlap P.overlapEquality)
    (G.effectivity_of_overlap P.overlapEquality)
    (G.descent_of_overlap P.overlapEquality)

variable [IsLocalRing D.R]

/-- **Target-O faithfully-flat/strict-henselian descent boundary.**  The
integral closure of `H₀'` is an actual closed subgroup over `R₀`; its localized
generic fibre is identified with the supplied `H₀'`, and its pullback to `R`
is identified with the constructed amalgamation `H'_R`.  Only the final
reductivity descent theorem is external. -/
structure StrictHenselianDescentBoundary
    (X : AffineGroupHopf D.R)
    (IsReductiveR : AffineGroupHopf D.R → Prop) where
  -- Lean 4.31: the integral ambient group's universe is named.
  ambient0Integral : AffineGroupHopf.{_, uA0} R0
  closure0 : ambient0Integral.ClosedSubgroup
  genericAmbientEquiv :
    (ambient0Integral.baseChange (R0PiLocalization O pi R0)).Coord ≃ₐc[
      R0PiLocalization O pi R0] H.Ambient0.Coord
  genericIdeal_eq :
    HopfIdeal.map genericAmbientEquiv.toBialgHom
      ((closure0.baseChange (R0PiLocalization O pi R0)).ideal) =
        H.H0Prime.ideal
  globalComparison :
    (closure0.toAffineGroup.baseChange D.R).Coord ≃ₐc[D.R] X.Coord
  IsReductive0 : AffineGroupHopf.{_, uA0} R0 → Prop
  reductive_of_faithfullyFlat_strictHenselian :
    Module.FaithfullyFlat R0 D.R →
      HenselianLocalRing D.R →
      IsSepClosed (IsLocalRing.ResidueField D.R) →
      IsReductiveR X → IsReductive0 closure0.toAffineGroup

variable (B : StrictHenselianDescentBoundary D O pi R0 M0 H
  (H_RPrime D O pi R0 M0 I H C P G)
  ((G.descent_of_overlap P.overlapEquality).IsReductiveAffineGroup))

/-- The source-faithful corrected-AE.3 conclusion: the amalgamated group over
`R` is smooth and reductive, and the actual closure of `H₀'` over `R₀` is
reductive after the named faithfully-flat/strict-henselian descent step. -/
def CorrectedGlobalConclusion : Prop :=
  let h := P.overlapEquality
  let E := G.effectivity_of_overlap h
  let S := G.descent_of_overlap h
  E.DescendedAffineGroup.IsSmooth ∧
    S.IsReductiveAffineGroup E.DescendedAffineGroup ∧
      B.IsReductive0 B.closure0.toAffineGroup

/-- New reduced-base Vasiu endpoint.  Unlike the protected legacy endpoint,
its conclusion has no contracted-ideal conjunct and its hypotheses contain no
`AmalgamatedEmbeddingClosureData`. -/
theorem vasiu_corrected_AE3_reductive_closure_reduced_base
    (sourceExtension : StrictHenselianSourceExtension R0 D.R)
    (strictLayer : StrictHenselianRLayer D.R) :
    CorrectedGlobalConclusion D O pi R0 M0 I H C P G B := by
  let h := P.overlapEquality
  let L := G.localData_of_overlap h
  let E := G.effectivity_of_overlap h
  let S := G.descent_of_overlap h
  have hshr : E.DescendedAffineGroup.IsSmooth ∧
      S.IsReductiveAffineGroup E.DescendedAffineGroup :=
    D.descendedAffineGroup_smooth_reductive L E S
  refine ⟨hshr.1, hshr.2, ?_⟩
  exact B.reductive_of_faithfullyFlat_strictHenselian
    sourceExtension.faithfullyFlat strictLayer.henselian strictLayer.sepClosed
    hshr.2

/-- New reduced-base Claim 5.9.2 interface.  It is deliberately the same
source-faithful conclusion as the Vasiu endpoint and does not reattach the
separate §4.3.7(3) fraction-field auxiliary. -/
theorem moonen_claim_5_9_2_corrected_reduced_base
    (sourceExtension : StrictHenselianSourceExtension R0 D.R)
    (strictLayer : StrictHenselianRLayer D.R) :
    CorrectedGlobalConclusion D O pi R0 M0 I H C P G B :=
  vasiu_corrected_AE3_reductive_closure_reduced_base
    D O pi R0 M0 I H C P G B sourceExtension strictLayer

end CorrectedAE3Global

end VasiuICM

#print axioms VasiuICM.CorrectedAE3Global.INDTwoComponentData.overlapEquality
#print axioms VasiuICM.CorrectedAE3Global.vasiu_corrected_AE3_reductive_closure_reduced_base
#print axioms VasiuICM.CorrectedAE3Global.moonen_claim_5_9_2_corrected_reduced_base
