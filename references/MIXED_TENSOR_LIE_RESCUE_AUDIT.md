# Mixed-tensor Lie rescue audit

## Initial source audit (before rescue edits)

The four requested files were inspected at commit `4668922`:

- `RequestProject/Verified/TensorPowerLieAction.lean`
- `RequestProject/Verified/MixedTensorLieAction.lean`
- `RequestProject/Conditional/MixedTensorLieStabilizer.lean`
- `RequestProject/Conditional/TwoTierMixedTensorFamily.lean`

The exact remaining proof placeholder in those files was:

```text
RequestProject/Verified/MixedTensorLieAction.lean:57:  sorry
```

It was the proof of `VasiuICM.mixedTensorInfinitesimalAction_lie`. There were no
other `sorry` or `admit` declarations in the four audited files. In particular,
the downstream declarations in `MixedTensorLieStabilizer.lean` and
`TwoTierMixedTensorFamily.lean` already had proof terms, but their soundness
still depended transitively on this one placeholder.

### Already proved before this rescue

The following ingredients were already closed without placeholders:

| Informal ingredient | Existing declaration |
|---|---|
| same-slot commutator identity | `VasiuICM.tensorPowerSlotAction_same_commutator` |
| different-slot commutation | `VasiuICM.tensorPowerSlotAction_commute_of_ne` |
| tensor-power Lie identity | `VasiuICM.tensorPowerInfinitesimalAction_lie` |
| dual Lie identity | `VasiuICM.dualInfinitesimalAction_lie` |
| dual tensor-power Lie identity | `VasiuICM.dualTensorPowerInfinitesimalAction_lie` |
| right-tensor commutator compatibility | `VasiuICM.rTensorHom_lie` |
| left-tensor commutator compatibility | `VasiuICM.lTensorHom_lie` |
| primal/dual cross commutation | `VasiuICM.mixedTensor_cross_commute` |

### Missing before this rescue

The sole missing result was the final bracket identity for the sum of the
primal-factor and dual-factor actions,
`VasiuICM.mixedTensorInfinitesimalAction_lie`.

## Final verification

The rescue added the generic theorem
`VasiuICM.lie_add_add_of_cross_commute`, together with an unequal-universe
regression example, and proved
`VasiuICM.mixedTensorInfinitesimalAction_lie` by decomposing the mixed action
as `PX + QX`.  The proof uses the existing tensor-power and dual tensor-power
Lie identities, right/left tensor commutator compatibility, primal/dual cross
commutation, and the generic commutator-of-sums theorem.  It does not re-expand
the slot sums.

No downstream public statement was changed.  In particular,
`AmbientLieRepresentation.tensorVariation_lie_of_both_stabilize` and
`MixedTensorFamily.infinitesimalStabilizerLie` compile using the now-proved
mixed-action theorem.  Neither two-tier Hodge file was modified.

The four requested direct Lean checks passed:

```text
lake env lean RequestProject/Verified/TensorPowerLieAction.lean
lake env lean RequestProject/Verified/MixedTensorLieAction.lean
lake env lean RequestProject/Conditional/MixedTensorLieStabilizer.lean
lake env lean RequestProject/Conditional/TwoTierMixedTensorFamily.lean
```

The full `lake build` passed with `Build completed successfully (8172 jobs)`.
The requested forbidden-token scan returned no matches anywhere under
`RequestProject`:

```text
rg -n '^\s*(sorry|admit)\b|\bunsafe\b|implemented_by|^\s*axiom\b' RequestProject
```

### Exact final axiom lists

The requested `#print axioms` checks produced:

```text
VasiuICM.lie_add_add_of_cross_commute:
  [propext, Classical.choice, Quot.sound]

VasiuICM.mixedTensorInfinitesimalAction_lie:
  [propext, Classical.choice, Quot.sound]

VasiuICM.AmbientLieRepresentation.mixedTensorLieAction:
  [propext, Classical.choice, Quot.sound]

VasiuICM.AmbientLieRepresentation.tensorVariation_lie_of_both_stabilize:
  [propext, Classical.choice, Quot.sound]

VasiuICM.MixedTensorFamily.infinitesimalStabilizerLie:
  [propext, Classical.choice, Quot.sound]

VasiuICM.TwoTierHodgeTensorData.locusLieRecovery:
  [propext, Classical.choice, Quot.sound]
```

Thus every requested declaration has exactly the accepted foundational axiom
footprint and none depends on `sorryAx`.
