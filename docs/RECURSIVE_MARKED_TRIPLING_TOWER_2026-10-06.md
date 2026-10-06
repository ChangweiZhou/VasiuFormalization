# Recursive marked tripling-lift tower

## Checked result

The existing `StandardModularLevelNine.tower R n` is canonically the scheme-level recursive simultaneous marked-lift tower of the already constructed projective tripling-formula morphism. This holds for arbitrary `R : Type` with `CommRing R`.

The recursion starts over `Spec(LevelNine R)`. Its successor is literally the product of the whole P- and Q-lift fibres over the preceding stage. The comparison preserves the actual transition morphisms, both markings, the original coefficient/scaling maps, and all four next-level coordinates. Two further composition laws retain the original level-three moduli base and arithmetic base `Spec R`.

The generic construction carries its proved comparison recursively; no caller-supplied isomorphism or desired conclusion is an input. The previous one-step/two-marking mathematics is reused. No binary relative group law or intrinsic multiplication-by-three interpretation is asserted.

Base commit: `feaea102f90e9e4c88cb3cb05322aef73cd52281`.
Toolchain: Lean 4.28.0; Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`.
Final specialization passed at 2026-10-06 00:53:33 UTC.

## Exact endpoints

Generic namespace: `VasiuICM.UniformTrisection.TowerLevel`.

- `markedLiftStage`, `markedLiftStage_succ`
- `iterateMarkedLiftSchemeIso`, `iterateMarkedLiftIso`
- `iterateMarkedLiftSchemeIso_transition`, `iterateMarkedLiftSchemeIso_over`
- `iterateMarkedLiftSchemeIso_P`, `iterateMarkedLiftSchemeIso_Q`
- `iterateMarkedLiftSchemeIso_liftP`, `iterateMarkedLiftSchemeIso_liftQ`
- The coordinate consumer retains `iterateBaseMap_a1`, `iterateBaseMap_a3`, `iterateBaseMap_lambda` and the four `iterate_next_markedP*` / `iterate_next_markedQ*` identities.

Concrete namespace: `VasiuICM.StandardModularLevelNine`.

- `towerMarkedLiftStage`, `towerMarkedLiftToBase`
- `towerMarkedLiftSchemeIso`, `towerMarkedLiftIso`
- `towerMarkedLiftSchemeIso_transition`
- `towerMarkedLiftSchemeIso_over`
- `towerMarkedLiftSchemeIso_over_moduliBase`
- `towerMarkedLiftSchemeIso_over_arithmeticBase`
- `towerMarkedLiftSchemeIso_P`, `towerMarkedLiftSchemeIso_Q`
- `tower_next_coordinates`

The base maps are the actual composites
`CoordinateRing R → LevelNine R → (tower R n).S` and
`R → CoordinateRing R → LevelNine R → (tower R n).S`.
The old `tower_indep` theorem is retained unchanged. Its `IndepOfOrder` predicate is a divisibility condition on relations; that predicate alone is not a full intrinsic torsion-basis theorem.

Sources:
[generic recursion](../RequestProject/Vasiu/UniformTrisectionMarkedLiftTower.lean),
[coefficient/coordinate compatibility](../RequestProject/Vasiu/UniformTrisectionMarkedLiftCoordinates.lean),
[concrete specialization](../RequestProject/Vasiu/StandardModularMarkedLiftTower.lean).

## Focused verification and recovery boundary

The final dependency closure has **72 project modules**: **61 exact reused source/import/artifact tuples and 11 current accepted focused checks**. Two other recovered tuples are no longer needed after the narrow import repair; they were not rerun. Missing byte artifacts required reconstruction even where historical passes were valid. Reconstruction is not counted as new mathematics.

All **42 named public recursive/specialization closures** use only `propext`, `Classical.choice`, and `Quot.sound`: 22 generic, 9 coordinate, and 11 concrete. The original generic module retains two linter warnings; coordinate and specialization logs have none. No full-project build or CI acceptance is claimed. See the [bounded verification index](../verification/recursive-marked-lifts-20261006/INDEX.json).

Two necessary import-footprint repairs preserve the mathematics:
- `StandardModularLevelNineFibre`: replace the umbrella Mathlib import with the actual affine-point and field-simplification imports; all subsequent mathematical text is unchanged.
- `StandardModularLevelNineStructure`: avoid an unrelated scheme/classifier import by using two distinctly named private copies of the existing group-lemma proofs, plus the specifically required imports. Public statements remain unchanged; the original donor module remains unchanged.

Failed attempts, including resource-guard stops and the final proof's intermediate beta-reduction error, are retained separately and excluded from accepted evidence. Resource profiles were changed prospectively with explicit approval; earlier stops have not been relabelled as passes.

## Required post-endpoint audit

### 1. Further 3-power construction and K-CERT

No further stage-by-stage construction above the existing level-nine base is needed. The checked recursion supplies those higher whole marked-lift schemes and their actual transition maps.

K-CERT still needs the base/moduli and exact generic-level comparison. The [existing level-nine source](../RequestProject/Vasiu/StandardModularIntegralLevelNine.lean) gives field-valued trisection and algebraically closed lift-realization, and explicitly does not claim arbitrary-base representability. Its scheme packaging supplies finite étale surjective geometry, not a K(9) identification. The generic `TowerLevel` recursion also cannot simply start at the level-three point T=(0,0), since its marked Y coordinates must be units. Reuse the constructed rings; do not infer an intrinsic full E[3^m]-basis or Shimura-level moduli theorem.

### 2. Actual prime-to-p source

The tower does **not** directly instantiate `ActualModularPrimeToPTowerSource`. That [live source interface](../RequestProject/Vasiu/StandardModularActualPrimeToPTower.lean) requires the all-level model/action, compact-open quotient universal properties, smooth tower, limit and extension clauses, exact level-three identification and a nontrivial action witness.

`isLimitOfLevels_of_principal` already assumes a `HeckeAction` and `FiniteLevelSystem`; it does not construct them from an arbitrary finite étale natural-number-indexed tower. The [production principal groups](../RequestProject/Vasiu/StandardModularAdjointPrimeToPLevel.lean) use the adjoint GL3 representation, so their comparison with the ordered GL2 markings must be proved, not treated as definitional.

### 3. Why 3-power levels are not cofinal

At a prime q different from 3 and p, multiplication by 3^n is a unit on Z_q, so K(3^n) never deepens the congruence condition there. Choose q>3, q≠p, and an integral adjoint root element supported at q with nonidentity reduction modulo q. It lies in every K(3^n), but not in K(q), hence not K(3q). Therefore no K(3^n) is contained in the neighborhood K(3q), even below K(3).

This is a mathematical audit argument from the actual congruence definition, **not a new Lean noncofinality theorem**. The existing cofinality result correctly ranges over all prime-to-p principal indices.

### 4. Smallest next arbitrary-N construction

For the actual production setting `5 ≤ p`, prime-to-p indices divisible by 9 remain cofinal: refine N to 9N. At p=3 that argument is unavailable. The present recursive theorem is over arbitrary `CommRing R`; invertibility of a general prime-to-p N is asserted only after the appropriate p-local arithmetic specialization, or under an explicit unit hypothesis.

The next substantive target is a proved relative multiplication/torsion theorem for the **existing pointed cubic**, followed by the finite étale full-basis locus above level nine and its actual divisibility-forgetting maps. It must supply base-change/composition compatibility, the comparison with the existing τ at 3, and the correct finite étale torsion and basis behavior.

Raw simultaneous lifts are insufficient when adding a new prime q≠3,p: multiplying a 9-torsion basis by q inverse modulo 9 produces q-lifts still of order 9. Such lifts must be excluded by a genuine full-basis condition. The 3-power independence argument does not automatically handle arbitrary prime factors. Existing [represented-tower machinery](../RequestProject/Concrete/LevelModuliTower.lean) consumes proved moduli packages and forgetting maps; it does not construct them.

### 5. Relative group law versus a narrower standard theorem

A separate project of explicit binary group-law formulas is not logically necessary. A **proved** theorem for a smooth proper geometrically connected genus-one curve with section can supply its canonical relative group structure, multiplication maps and prime-to-characteristic torsion/basis schemes. Genus-one and geometric-connectedness hypotheses still have to be proved for the existing cubic; properness, smoothness and a section alone are insufficient. The relative genus-one/Picard and torsion route is described in [Mihatsch, Theorems 7.20 and 9.5 and Corollary 9.20](https://amihatsch.github.io/ref/EC.pdf).

Unary maps and degrees alone do not prove basis or relabelling compatibility. The narrower theorem must actually prove this mathematics, not package it as supplied conclusions. The pinned Mathlib affine-point group is field-valued; its division-polynomial API is not an already available relative [N]/basis-scheme theorem. The imported FLT `LevelModuliPackage` is an interface, not an arbitrary-level producer. No toolchain port is justified merely by those names.

## Remaining scope

This tranche removes the recursive whole marked-lift comparison obligation. It does not close K-CERT, the arbitrary prime-to-p cofinal all-level producer, the actual quotient/generic-level comparisons, EP/healthiness, CM reciprocity/canonical descent, or the final pre-abelian integral-model theorem. No arbitrary-N, binary group-law, CM or general Va3-interface implementation was started.

