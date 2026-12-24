import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import RequestProject.Audit.Attributes
import RequestProject.MoonenClaim592ActualSourceCore

/-!
# The trivial model of the corrected AE.3 / Claim 5.9.2 signatures

**AUDIT MODULE — NOT MATHEMATICS OF THE PROJECT.**

This module completes the Gate G1 trivial-model certificates for the two
remaining Moonen-facing endpoints,
`VasiuICM.vasiu_corrected_AE3_reductive_closure` and
`VasiuICM.moonen_claim_5_9_2_from_actual_corrected_source`.

Unlike the `PUnit`-only interpretation of `RequestProject/Audit/TrivialMoonenModel.lean`,
the corrected AE.3 source package now demands a genuine *strictly henselian*
base: a henselian local ring with separably closed residue field and a local
structure map.  The trivial interpretation therefore has to supply an actual
field, `AlgebraicClosure ℚ`; everything above the base is still degenerate.

The moral is unchanged and is what Gate G1 enforces: an endpoint quantified over
these signatures is a **blueprint**, not a theorem about Shimura varieties.  The
conclusion of the corrected AE.3 endpoint reduces here to
`True ∧ True ∧ (S = S)`.
-/

namespace Moonenv.TrivialAE3Model

open VasiuICM
open scoped TensorProduct

/-! ## The base: an algebraically closed field is strictly henselian -/

/-- Any field is its own residue field. -/
noncomputable def residueFieldEquiv (K : Type) [Field K] :
    K ≃+* IsLocalRing.ResidueField K :=
  RingEquiv.ofBijective (IsLocalRing.residue K)
    ⟨(IsLocalRing.residue K).injective, Ideal.Quotient.mk_surjective⟩

/-- Hence the residue field of an algebraically closed field is algebraically
closed, and in particular separably closed. -/
noncomputable instance residueField_isAlgClosed (K : Type) [Field K] [IsAlgClosed K] :
    IsAlgClosed (IsLocalRing.ResidueField K) :=
  IsAlgClosed.of_ringEquiv K _ (residueFieldEquiv K)

/-- The base field of the trivial AE.3 interpretation. -/
noncomputable abbrev Base : Type := AlgebraicClosure ℚ

/-! ## The trivial corrected AE.3 source package -/

/-- **The trivial interpretation of Vasiu's corrected AE.3 source package.**
The base is the algebraically closed field `Base` (which is a strictly
henselian local ring, so the concrete henselization conditions really are
verified rather than assumed); every group, module, cover index and coordinate
algebra above it is degenerate. -/
noncomputable def trivialAE3Source : VasiuAE3ActualSourceData.{0} where
  R₀ := Base
  R := Base
  commRingR₀ := inferInstance
  domainR₀ := inferInstance
  localR₀ := inferInstance
  noetherianR₀ := inferInstance
  commRingR := inferInstance
  reducedR := inferInstance
  localR := inferInstance
  strictHenselizationMap := RingHom.id Base
  henselianR := inferInstance
  strictHenselization_isLocalHom := inferInstance
  residueField_sepClosed := inferInstance
  M := Base
  addCommGroupM := inferInstance
  moduleM := inferInstance
  finiteM := inferInstance
  freeM := inferInstance
  noetherianR := inferInstance
  AmbientGroup := AffineGroupHopf.trivial Base
  projector := 0
  projector_idempotent := fun _ => rfl
  ProjectorLie := LinearMap.range (0 : Module.End Base Base →ₗ[Base] Module.End Base Base)
  projectorLie_eq_range := rfl
  AUTss := PUnit
  groupAUTss := inferInstance
  autssActionOnProjectorLie := fun _ x => x
  Index := PUnit
  indexFintype := inferInstance
  indexDecidableEq := inferInstance
  quotientIdeal := fun _ => ⊥
  LocalCoordinateAlgebra := fun _ => Base
  localCommRing := fun _ => inferInstance
  localAlgebra := fun _ => inferInstance
  LocalReductiveClosureGroup := fun _ => AffineGroupHopf.trivial Base
  localGroupCoordEquiv := fun _ => AlgEquiv.refl
  OverlapCoordinateAlgebra := fun _ _ => Base
  overlapCommRing := fun _ _ => inferInstance
  overlapAlgebra := fun _ _ => inferInstance
  restrictLeft := fun _ _ => AlgHom.id Base Base
  restrictRight := fun _ _ => AlgHom.id Base Base
  TripleOverlapCoordinateAlgebra := fun _ _ _ => Base
  tripleCommRing := fun _ _ _ => inferInstance
  tripleAlgebra := fun _ _ _ => inferInstance
  overlapToTripleLeft := fun _ _ _ => AlgHom.id Base Base
  overlapToTripleRight := fun _ _ _ => AlgHom.id Base Base
  nilradical := ⊥
  nilpotenceExponent := 1
  nilpotenceExponent_pos := le_refl 1
  nilradical_nilpotent := pow_one _

/-- The pairwise overlap of the audit model.  The two full overlap groups are
**actual closed subgroups of an actual affine group**: both are `μ₂` inside the
multiplicative group `𝔾ₘ` over `Base`.  This is the anti-vacuity witness for
the pairwise-overlap group migration: the overlap equality below is an equality
of genuine Hopf closed subgroups, and `mu_two_ne_whole` records that `μ₂` is not
the whole ambient group, so the equality is not the degenerate one.  Everything
above the two full groups (reduced special fibre, torus, root data) is still
degenerate, which is exactly what Gate G1 is about. -/
noncomputable def trivialOverlap (i j : trivialAE3Source.Index) :
    AE3ActualPairwiseOverlap.{0} trivialAE3Source i j where
  ambientGroup := AffineGroupHopf.multiplicativeGroup Base
  leftGroup := AffineGroupHopf.mu Base 2
  rightGroup := AffineGroupHopf.mu Base 2
  ReducedAmbientGroup := PUnit
  leftReducedGroup := Set.univ
  rightReducedGroup := Set.univ
  reduction := fun _ => PUnit.unit
  left_reduction := trivial
  right_reduction := trivial
  Torus := PUnit
  leftTorus := Set.univ
  rightTorus := Set.univ
  LieAmbient := PUnit
  leftTorusLie := Set.univ
  rightTorusLie := Set.univ
  Root := PUnit
  rootFintype := inferInstance
  rootDecidableEq := inferInstance
  RootSubgroup := fun _ => PUnit
  leftRootSubgroup := fun _ => Set.univ
  rightRootSubgroup := fun _ => Set.univ

/-- The trivial typed case evidence, in the easy `p`-Lie recoverable branch. -/
noncomputable def trivialCaseEvidence (i j : trivialAE3Source.Index) :
    AE3ActualTypedCaseEvidence.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0} (trivialOverlap i j) :=
  .pLieRecoverable
    { ActualTorusRecoveryData := PUnit
      actualTorusRecoveryData := PUnit.unit
      torusEquality := rfl
      normalizedRootEquality := fun _ => rfl
      BigCellRecoveryTheorem := fun _ _ => rfl }

/-! ### Anti-vacuity of the migrated pairwise overlap groups

The overlap equality produced by the typed case evidence is an equality of
actual Hopf closed subgroups of an actual affine group, and the subgroup in
question is not the whole ambient group. -/

/-- The overlap equality of the audit model is an equality of actual closed
subgroups of `𝔾ₘ` over `Base`. -/
theorem trivialOverlap_groups_eq (i j : trivialAE3Source.Index) :
    (trivialOverlap i j).leftGroup = (trivialOverlap i j).rightGroup :=
  (trivialCaseEvidence i j).fullOverlapEquality

/-- The two overlap groups of the audit model are both `μ₂ ⊆ 𝔾ₘ`. -/
theorem trivialOverlap_leftGroup_eq_muTwo (i j : trivialAE3Source.Index) :
    (trivialOverlap i j).leftGroup = AffineGroupHopf.mu Base 2 := rfl

/-- The equality of the overlap groups gives an equality of their defining Hopf
ideals — the derived content that the pre-migration set equality could not
express. -/
theorem trivialOverlap_ideals_eq (i j : trivialAE3Source.Index) :
    (trivialOverlap i j).leftGroup.ideal = (trivialOverlap i j).rightGroup.ideal :=
  (trivialOverlap i j).leftIdeal_eq_rightIdeal (trivialOverlap_groups_eq i j)

/-- **Negative witness.**  The common overlap group `μ₂` is *not* the whole
ambient group `𝔾ₘ`, so the migrated overlap equality is an equality of a proper
closed subgroup with itself, not a vacuous identity of the ambient group. -/
theorem trivialOverlap_leftGroup_ne_whole (i j : trivialAE3Source.Index) :
    (trivialOverlap i j).leftGroup ≠
      AffineGroupHopf.ClosedSubgroup.whole (AffineGroupHopf.multiplicativeGroup Base) :=
  AffineGroupHopf.mu_ne_whole (k := Base) 2

/-- The trivial coordinate-overlap isomorphism theorem. -/
noncomputable def trivialCoordinateOverlap :
    AE3CoordinateOverlapIsomorphismTheorem trivialAE3Source trivialOverlap
      trivialCaseEvidence where
  overlapSymm_of_groupEquality := fun _ _ _ => AlgEquiv.refl
  overlapSymm_left := fun _ _ _ _ => rfl
  overlapSymm_right := fun _ _ _ _ => rfl

/-- The trivial triple-overlap cocycle. -/
noncomputable def trivialTripleCocycle :
    AE3ActualTripleCocycleTheorem trivialAE3Source trivialOverlap
      trivialCaseEvidence trivialCoordinateOverlap where
  cocycle := fun _ _ _ _ => rfl

/-- The affine amalgam diagram of the trivial AE.3 model. -/
noncomputable abbrev trivialDiagram : FiniteAffineAmalgamDiagram :=
  vasiuAE3FiniteAffineAmalgamDiagram trivialAE3Source trivialOverlap
    trivialCaseEvidence trivialCoordinateOverlap trivialTripleCocycle

/-- The trivial local affine-group descent data. -/
noncomputable def trivialLocalData :
    trivialDiagram.LocalAffineGroupDescentData where
  LocalAffineGroup := fun _ => AffineGroupHopf.trivial Base
  localCoordEquiv := fun _ => AlgEquiv.refl

/-- On the one-chart trivial cover every family is compatible, so the
compatible-family equalizer is the base field itself.  This is the actual
algebra equivalence the represented descended group needs. -/
-- Lean v4.37: instance search no longer unfolds `trivialDiagram` to see that its base ring is
-- `Base`, so the equalizer's `Base`-algebra structure is supplied here (it is the same one).
noncomputable local instance trivialEqualizerAlgebra : Algebra Base trivialDiagram.Equalizer :=
  (inferInstance : Algebra trivialDiagram.R trivialDiagram.Equalizer)

noncomputable def trivialEqualizerEquiv : trivialDiagram.Equalizer ≃ₐ[Base] Base where
  toFun a := a.1 PUnit.unit
  invFun b := ⟨fun _ => b, fun _ _ => rfl⟩
  left_inv a := by apply Subtype.ext; funext i; rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The trivial effectivity data: the descended object is the trivial affine
group `Spec Base`, whose coordinate algebra is the equalizer. -/
noncomputable def trivialEffectivity :
    trivialDiagram.AffineGroupDescentEffectivity trivialLocalData where
  DescendedAffineGroup := AffineGroupHopf.trivial Base
  coordinateEquiv := trivialEqualizerEquiv
  localPullback := fun _ => AffineGroupHopf.Hom.id (AffineGroupHopf.trivial Base)
  localPullback_coord := fun _ _ => rfl

/-- The trivial smooth/reductive descent theorems.  Smoothness is the actual
coordinate-algebra property; only reductivity remains an external predicate. -/
noncomputable def trivialDescentTheorems :
    trivialDiagram.QuotientCoverDescentTheorems trivialLocalData
      trivialEffectivity where
  IsReductiveAffineGroup := fun _ => True
  localSmooth := fun _ => by
    change Algebra.Smooth Base Base
    infer_instance
  localReductive := fun _ => trivial
  smooth_of_effective_quotient_descent := fun _ => by
    change Algebra.Smooth Base Base
    infer_instance
  reductive_of_effective_quotient_descent := fun _ => trivial

/-- The trivial embedding/closure data: the ambient affine group is `Spec Base`,
the amalgamated group is cut out by the zero Hopf ideal (so it is all of the
ambient group), and its generic fibre is the whole generic fibre.  The schematic
closure is then *computed*, not chosen, and the endpoint's closure equality is a
theorem about it. -/
noncomputable def trivialEmbeddingClosure :
    trivialDiagram.AmalgamatedEmbeddingClosureData trivialLocalData
      trivialEffectivity where
  domainR := inferInstanceAs (IsDomain Base)
  noetherianR := inferInstanceAs (IsNoetherianRing Base)
  K := Base
  fieldK := inferInstanceAs (Field Base)
  algebraRK := inferInstanceAs (Algebra Base Base)
  fractionRingRK := inferInstanceAs (IsFractionRing Base Base)
  ambient := AffineGroupHopf.trivial Base
  descendedIdeal := ⊥
  descendedCoordEquiv := HopfIdeal.botQuotientBialgEquiv
  descendedFlat := inferInstanceAs (Module.Flat Base (Base ⧸ (⊥ : Ideal Base)))
  genericIdeal := ⊥
  genericFibre_eq_original := Ideal.map_bot

/-- The trivial standard SGA 3 / affine-descent theorem package. -/
noncomputable def trivialStandardDescent :
    VasiuAE3ActualStandardDescentTheorems trivialAE3Source trivialOverlap
      trivialCaseEvidence trivialCoordinateOverlap trivialTripleCocycle where
  localData := trivialLocalData
  localGroups_eq_source := fun _ => BialgEquiv.refl Base Base
  effectivity := trivialEffectivity
  smoothReductiveDescent := trivialDescentTheorems
  embeddingClosure := trivialEmbeddingClosure
  ambient_eq_source := BialgEquiv.refl Base Base

/-! ## Running the public endpoints on the trivial model -/

/-- **The corrected AE.3 reductive-closure endpoint, applied to the trivial
model.**  This is not a mathematical result; it is the Gate G1 certificate that
the endpoint's hypotheses are inhabited by an interpretation in which
smoothness and reductivity mean `True`. -/
theorem trivialAE3_reductive_closure_endpoint :
    AE3CorrectedReductiveClosure trivialDiagram
      (vasiuAE3CorrectedGlobalClosureData trivialAE3Source trivialOverlap
        trivialCaseEvidence trivialCoordinateOverlap trivialTripleCocycle
        trivialStandardDescent) :=
  vasiu_corrected_AE3_reductive_closure trivialAE3Source trivialOverlap
    trivialCaseEvidence trivialCoordinateOverlap trivialTripleCocycle
    trivialStandardDescent

/-- **The Claim 5.9.2 endpoint, applied to the trivial model.** -/
theorem trivialAE3_claim_5_9_2_endpoint :
    MoonenClaim592Corrected trivialDiagram
      (vasiuAE3CorrectedGlobalClosureData trivialAE3Source trivialOverlap
        trivialCaseEvidence trivialCoordinateOverlap trivialTripleCocycle
        trivialStandardDescent) :=
  moonen_claim_5_9_2_from_actual_corrected_source trivialAE3Source trivialOverlap
    trivialCaseEvidence trivialCoordinateOverlap trivialTripleCocycle
    trivialStandardDescent

/-- **Reduction theorem (Gate G1).**  In the trivial model the conclusion of
Claim 5.9.2 is `True ∧ True ∧ (Set.range id = Set.range id)`, hence carries no
information about reductive closures of group schemes. -/
theorem trivialAE3_conclusion_reduces :
    MoonenClaim592Corrected trivialDiagram
      (vasiuAE3CorrectedGlobalClosureData trivialAE3Source trivialOverlap
        trivialCaseEvidence trivialCoordinateOverlap trivialTripleCocycle
        trivialStandardDescent) ↔
      (True ∧ True ∧ (Set.range (id : PUnit → PUnit) = Set.range (id : PUnit → PUnit))) := by
  constructor
  · intro _
    exact ⟨trivial, trivial, rfl⟩
  · intro _
    exact trivialAE3_claim_5_9_2_endpoint

/-- The same statement in the form used by the audit report. -/
theorem trivialAE3_conclusion_is_true :
    MoonenClaim592Corrected trivialDiagram
      (vasiuAE3CorrectedGlobalClosureData trivialAE3Source trivialOverlap
        trivialCaseEvidence trivialCoordinateOverlap trivialTripleCocycle
        trivialStandardDescent) ↔ True :=
  iff_true_intro trivialAE3_claim_5_9_2_endpoint

/-! ## Registration with the gates -/

attribute [moonenv_trivial_model VasiuICM.vasiu_corrected_AE3_reductive_closure]
  trivialAE3_reductive_closure_endpoint

attribute [moonenv_trivial_model VasiuICM.moonen_claim_5_9_2_from_actual_corrected_source]
  trivialAE3_claim_5_9_2_endpoint

end Moonenv.TrivialAE3Model
