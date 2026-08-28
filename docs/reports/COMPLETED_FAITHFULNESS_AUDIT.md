# Completed-local faithfulness dependency audit

## Central conclusion

A section selects a factor; it does not make the base map injective.

`GSTCompletedLocalBaseData` deliberately does **not** assume that
`evaluation : R →+* V` is injective.  The induced `R`-algebra structure on `V`
is needed to formulate compatible algebra-valued points and select local
factors, but the map need not be faithful.

Faithfulness of a selected finite factor is now obtained from faithfulness of
the total finite algebra and pretransitivity of the structural action on its
henselian factors.  It is never obtained from the section to `V` on the
preferred relative completed-local path.

## Audited declarations

| Occurrence / declaration | Why it was needed | Kind of map | Justified? | Replacement |
|---|---|---|---|---|
| `RawCompletedStageSystem` former `[FaithfulSMul R V]` parameter | Used only by its former tower constructor to infer every selected factor faithful from its section | Evaluation map | No | Removed. The bare raw system now contains sections solely for factor selection. |
| `RawCompletedTwoGroupStageSystem` former `[FaithfulSMul R V]` parameter | Inherited the same global assumption | Evaluation map | No | Removed, including all namespace variable blocks in the relative bridge and equivalence files. |
| `completedSelectedStageTowerData_of_rawSystem.stageFaithful` | Populated structural stage faithfulness using the section-based lemma | Evaluation map | No | The constructor was removed from the bare raw system. `selectedStageFaithful_of_relativeSystem` proves bounded stage faithfulness inductively, and `completedSelectedStageTowerData_of_twoGroupRawSystem` uses it to construct the actual tower. |
| `selectedCompletedAdjacent_trivial_or_quadratic` former `[FaithfulSMul R V]` | Installed faithfulness of the section-selected factor | Evaluation map | No | It derives pretransitivity from invariant identity plus `FaithfulSMul R C`, then invokes `selectedFactor_faithful_of_pretransitive`. |
| `relativeAdjacentAlternative_of_rawSystem` former `hSelectedFaithful : FaithfulSMul Sᵢ V` | Used the next section to prove `Sᵢ → Sᵢ₁` injective and the relative selected factor faithful | Evaluation/section map | No | Removed. `relativeSelectedFactor_faithful` uses `D.faithful`, relative invariants, and transitivity; `relativeNextSelected_faithful` transports this across the relative selected-factor equivalence. |
| `selectedFactor_faithful` in `CompletedAdjacentAlternative.lean` | A general legacy lemma saying an injective map to a local target makes the selected factor faithful | Evaluation map when instantiated with `V` | Mathematically valid under its explicit hypothesis, but not source-faithful for completed GST evaluation | Retained as an unrelated general lemma; it is absent from the repaired preferred dependency chain. |
| `CompletedSelectedStageTowerData.stageFaithful` | Needed for fraction-ring and quadratic-normalization constructions | Structural map `R → Sᵢ` | Yes | Supplied propositionally on actual bounded stages by `selectedStageFaithful_of_relativeSystem`: stage zero via `zeroEquiv`, successors via relative total faithfulness, transitivity, factor faithfulness, equivalence transport, and composition. |

## New structural chain

1. `factor_faithful_of_pretransitive` proves every factor faithful from the
   faithful total algebra and pretransitivity.
2. `selectedFactor_faithful_of_pretransitive` specializes it to the factor
   selected by the algebra-valued point.
3. `relativeSelectedFactor_faithful` derives pretransitivity from the actual
   relative invariant action.
4. `relativeNextSelected_faithful` transports faithfulness across
   `relativeSelectedEquivNextSelectedOverBase`.
5. `selectedStageFaithful_of_relativeSystem` composes these structural maps by
   finite-index induction.

## Source-hygiene search

Repository-wide Lean search after the repair finds no occurrence of
`FaithfulSMul R V` or `FaithfulSMul (T.SelectedCompletedStage i) V` in the raw
or relative preferred completed-local infrastructure.  The only remaining
`FaithfulSMul R V` text in Lean is the explicit hypothesis of the standalone
legacy lemma `selectedFactor_faithful`; it is not used by the repaired path.
