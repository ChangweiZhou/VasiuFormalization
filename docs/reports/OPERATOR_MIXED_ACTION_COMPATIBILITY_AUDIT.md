# Operator/mixed-action compatibility audit

## Checkpoint and name translation

The reported checkpoint files are present and compile. The committed names are
`projectorCarrierToMixedTensorEquiv`, `killingCarrierToMixedTensorEquiv`, and
`inverseKillingCarrierToMixedTensorEquiv`, with the actual tensors and family in the
`DerivedOperatorMixedTensors` namespace. No duplicate carrier bridge was introduced.

## Completed before rescue

- primal and negative-contragredient actions on mixed tensors, including Lie compatibility;
- the canonical finite-free Hom–tensor equivalence and its action compatibility;
- canonical `End(M)` and `End(M)*` tensor carriers and their action compatibility;
- canonical four-factor permutations and their action compatibility;
- binary-tensor/TensorPower-two and grouped mixed-tensor action compatibility;
- the projector carrier equivariance theorem;
- the definitions of the Killing and inverse-Killing carriers and all downstream
  variation, fixedness, and common-kernel statements.

Contrary to the previous audit, the Killing and inverse-Killing carrier equivariance
proofs were not complete at that checkpoint: both still contained executable `sorry`s.

## Completed in rescue

- `tensorProductComm_action_compatible`: the Killing proof requires the grouped tensor
  commutor after four-factor interchange;
- `finiteFreeReflexivityEquiv_doubleDual_action_compatible` and its inverse orientation:
  the inverse-Killing proof requires double-contragredient/reflexivity compatibility;
- `killingCarrierToMixedTensorEquiv_action_compatible`, transported through the generic
  Hom carrier, both dual-endomorphism factors, four-factor interchange, the grouped
  commutor, and grouped-to-mixed flattening;
- `inverseKillingCarrierToMixedTensorEquiv_action_compatible`, transported through the
  generic Hom carrier, canonical reflexivity, both endomorphism factors, four-factor
  interchange, and grouped-to-mixed flattening;
- consequently, genuine operator-form characterizations of all three actual mixed-tensor
  fixed equations and the genuine simultaneous common-kernel theorem.

## Still source-specific

- proving that the source's actual integral Lie algebra annihilates `π₀`, `B`, and `B*`;
- reverse stabilizer inclusion or exact target-Lie recovery where required;
- perfect restricted trace and actual Killing-form hypotheses;
- tensor admissibility;
- root-subgroup and torus reconstruction, including root-`sl₂` and integral exponentials;
- smooth reductivity and schematic-closure equality.

## Important nonclaims

- Equivariance does not itself prove invariance.
- Invariance does not prove exact stabilizer recovery.
- Exact Lie stabilizer recovery does not prove schematic reductivity.
- Degree-four carrier/action compatibility alone does not prove tensor admissibility.
