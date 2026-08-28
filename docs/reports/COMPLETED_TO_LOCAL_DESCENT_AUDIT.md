# Completed-to-local descent audit

## Exact comparison

- `R₀` is the original selected local ring, represented by the first parameter of `GSTCompletedLocalBaseData`.
- `R` is the completed strictly henselian local ring represented by its second parameter.
- `E₀` is the original selected local cover branch.
- `Ê` is the final selected completed factor `T.SelectedCompletedStage T.length`.
- `R₀ → R` is `Dbase.baseMap`; its algebra structure is `Dbase.baseMap.toAlgebra` and faithful flatness is `Dbase.baseMap_faithfullyFlat`.
- The required comparison is `TensorProduct R₀ R E₀ ≃ₐ[R] Ê`.

`GSTCompletedLocalBaseData` supplies the two base rings, base map, and faithful flatness. `RawCompletedTwoGroupStageSystem` supplies the completed semilocal stages and selected factors. `CompletedLocalCoverAdapter.finalComparison` supplies the previously absent identification of the final selected factor with completed base change of the original branch.

This equivalence is geometric construction data: it identifies which factor of the completed semilocal algebra comes from the chosen original local branch. It neither asserts nor implies étaleness by itself, and the comparison structures contain no étaleness or module-finiteness field.

## Supersession

The prerequisite statements in `DESCENT_WITT_LIFT_REPORT.md` saying that the completed theorem was unavailable are stale. `sectioned_finite_twoGroup_completedCover_isEtale_actual` now exists; the remaining source-specific obligation is construction of the completed-branch comparison.
