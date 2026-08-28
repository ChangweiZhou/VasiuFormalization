# Minimal core boundary

The repository verifies three local algebraic kernels used in Vasiu's program: the completed Kummer/finite-2-group contradiction, forward invariance of the projector/Killing degree-four tensors conditional on perfect trace/Killing data, and the truncated-exponential one-parameter law conditional on factorial units and root-vector p-nilpotence.

| Lean theorem | source passage | primitive inputs | conclusions derived internally | standard external interfaces | Vasiu/Shimura-specific external interfaces | explicitly unproved next step |
|---|---|---|---|---|---|---|
| `Conditional.sectioned_finite_twoGroup_completedCover_isEtale_actual` | completed-local finite-2-group/Kummer argument associated to the corrected preabelian source, Lemma 6.8.1 | a `RawCompletedTwoGroupStageSystem`, adjacent standard data, completed quadratic base data, `2` a unit, and terminal étaleness away from the uniformizer | adjacent alternatives, relative faithfulness, étaleness away from the uniformizer at every selected stage, first bad stage, horizontal even multiplicity, and the sectioned quadratic contradiction | strict-henselian finite-étale triviality; localization, tame-invariant, and finite-product interfaces | construction of the supplied completed raw tower and its terminal comparison from the global geometry | construct the required completed data in the intended geometric case |
| `Conditional.gst_preabelian_finiteLevel_sourceDerived` | finite-level consequence of the same going-up passage | finite Galois data, finite 2-group tower, `2` a unit, finite presentation, canonical-lift density and geometry, generic étaleness, purity | raw completed tower and terminal comparison from the geometry package, local étaleness, Galois propagation, special-fibre component argument, then finite étaleness | faithfully-flat formal-étale descent and Zariski–Nagata purity interfaces | `Open.GSTCanonicalLiftReductionsDense` (source-specific density), `CanonicalWittLiftGeometry`, and generic étaleness | prove density, construct canonical-Witt-lift geometry, and discharge purity in the source setting |
| `targetLie_le_degreeFourTensorStabilizer_of_perfectForms` | §3.2 / Proposition `prop:lie-recovery`, forward degree-four tensor invariance | `EndLieTraceKillingData R M`, visibly including finite freeness and perfect restricted trace and actual Killing forms | constructs the trace projector and actual Killing/inverse-Killing operators and proves that the target Lie algebra fixes their actual degree-four mixed tensors | finite-free module, duality, trace, Lie algebra, and mixed-tensor interfaces | the perfect trace/Killing package itself is assumed, not derived | reverse stabilizer recovery, reductivity, and schematic-closure equality |
| `truncatedExp_smul_mul_truncatedExp_smul`; `RootVectorNilpotenceData.rootOneParameter_zero`, `_add`, `_isUnit`, `_inverse` | §3.2 truncated root-vector exponential step | a commutative ring, explicit `IsUnit` witnesses for factorials below `p`, and `X^p = 0`; the wrapper additionally stores a prime `p` and a chosen endomorphism | inverse-factorial convolution; all terms of total degree at least `p` vanish from `X^p=0`; additive law; identity; unit and inverse at `-t` | commutative-ring/module and finite-sum algebra only; **no field or `ℚ`-algebra assumption** | the chosen root vector and its `p`-nilpotence are supplied | derive nilpotence from root-`sl₂` bounds and construct a root subgroup scheme |

`rootOneParameter` is an endomorphism-valued function with proved group laws. It is not a root subgroup scheme, does not claim representability by `G_a`, and is not a morphism of affine group schemes.

The tensor theorem assumes rather than derives the finite-free/perfect trace and Killing package. It claims only forward inclusion in an infinitesimal stabilizer. The former wrapper `integral_targetLie_le_degreeFourTensorStabilizerLie` is deprecated because its DVR, reducedness, and faithful-flatness context is extraneous to its proof.

These three kernels remain separate. They do **not** prove:

- Proposition `prop:lie-recovery` in full;
- Moonen's tensor-stabilizer/reductivity concern;
- construction of root or torus subgroup schemes;
- smooth reductivity or schematic-closure equality;
- Hodge formal smoothness;
- good Hodge covers;
- the full preabelian integral-model theorem.
