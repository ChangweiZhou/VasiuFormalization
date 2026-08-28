# Actual étale-away propagation report (2026-07-22)

This report supersedes earlier statements that one-step descent or reverse propagation was blocked.

1. **Reverse induction.** `etaleAway_propagates_to_rawStage` uses `Nat.decreasingInduction`, starting at `T.length` and descending from `i+1` to `i`.
2. **One-step descent.** Each induction step invokes the verified `etaleAway_descends_one_adjacentStage` with the actual adjacent order-two invariant data.
3. **Raw stages.** The theorem gives étaleness away from `π` for every raw stage `i ≤ T.length`; endpoint corollaries cover zero and the predecessor.
4. **Actual decomposition.** At each stage, `localizedStageDecomposition` localizes the stored finite product decomposition.
5. **Selected factor.** `etaleAway_selectedFactor_of_decomposition` passes étaleness to the factor selected by `T.stageSection i`.
6. **Constructed tower.** `selectedTower_length`, `selectedTower_stage`, and `etaleAway_propagates_to_constructedSelectedTower` identify and cover the derived selected tower.
7. **External standard inputs.** The only product inputs are `FiniteProductLocalizationPackage` and `FiniteProductEtaleFactorPackage`; neither contains a tower-stage étaleness conclusion.
8. **Axioms.** Kernel inspection reports only `propext`, `Classical.choice`, and `Quot.sound` (or a subset) for the principal propagation theorems.
9. **Build.** The focused module and full project build successfully.
10. **Hygiene.** The new modules contain no `sorry`, `admit`, `unsafe`, or `implemented_by`. Two pre-existing `all_goals try exact?` occurrences remain in `LocalizedTameInvariant.lean` and `HenselianFactorTransitivity.lean`; both already compile and neither occurs in a new module.
