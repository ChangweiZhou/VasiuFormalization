# Analytic source correction — read-only review, 2026-11-02

M1156 terminal `VasiuICM.StandardModularPeriodUniformization.originalShimuraTowerPeriodMap_away_equivariant` assumes p prime, Nat.Coprime 3 p and 5≤p. For x:ComplexShimuraTowerPoints and a represented away group element h, it equates originalShimuraTowerPeriodMap(x) composed with the independently constructed action to originalShimuraTowerPeriodMap of literal right translation by the explicit inverse-parameter lift. This is not a Bijective conclusion.

`OriginalShimuraTowerPeriodMap.lean:12` has exact type `ComplexShimuraTowerPoints → (Spec (CommRingCat.of ℂ) ⟶ awayIndependentRationalLimitScheme p)`; `ModularCurveComplexUniformization.lean:122–168` defines the rational-left quotient before a right-level quotient. `FullAdelicOriginalIntegralEquivariance.lean:52–57`, theorem `fullAdelicOriginalLimitPoint_restrictionKernel`, takes `u : generalLinearTwoMatrixIntegralSubgroup` and `hu : fullIntegralAwayMatrixRestriction p hp u = 1`, proving the original point at `(J,g*u.val)` equals that at `(J,g)`. Consequently the source-identification obligation must first specify the intended fixed-p-level quotient and prove the corresponding comparison. Do not demand injectivity of the unquotiented-at-p full-tower map or assert its noninjectivity without a theorem.

The arithmetic generic-fibre isomorphism `awayOriginalFullIndependentGenericIso` targets `awayIndependentRationalLimitScheme p`; its scope does not identify a separate canonical Shimura source. Principal-three source bijectivity (`principalThreePeriodClassifyingEquiv`, `actualPrincipalThreeComplexUniformization`) is already available, but is not by itself a full fixed-p/all-level source identification. The spelling `canonicalShimuraSource` was not verified as a declaration and should be treated as descriptive language unless an exact definition is supplied.

Exact retained source-interface caveats: `ModularGenericMapBoundaryCore.lean` dispatches `mapPackageBoundary` by datum/base, ignoring group, level and particular finite morphism; it is explicitly not a global canonical Shimura functor. `StandardModularActualFiniteProduction.lean` limits exact principal-three interpretation to that finite level. `TargetMSourceFaithful.lean:37–47` still accepts independent V, genericIso, genericAction and equivariance. `boundaryOfGeneric_genericShimuraVariety_base` assigning the same V across G,H,X does not produce level-sensitive canonical semantics.

M1156 exact source/receipt/log are retained in ../M1156_EXACT_REMOTE_FILES.json and independently source-hash checked by the read-only reviewer. Other source descriptions above are the reviewer's exact source inspection, not newly recompiled declarations in isolated5. No new theorem, shortcut, noninjectivity result or recovered historical acceptance manifest is claimed.

## Exact remote source verification and historical caveat

The read-only reviewer re-fetched the following at M1156 commit `2b51888f6e779eda387fedead8a0914b063ce5ed` and matched computed Git blobs to `M1156_REQUESTPROJECT_TREE.json`:
- `RequestProject/Vasiu/OriginalShimuraTowerPeriodMap.lean`: `388ff62695ed60d88d3a4b758afcd192c5414f76`.
- `RequestProject/Vasiu/ModularCurveComplexUniformization.lean`: `f13218cb54af94931c2a019a0f6497e548358df0`.
- `RequestProject/Vasiu/FullAdelicOriginalIntegralEquivariance.lean`: `30bb2eed5deaad58b97af039cb1a67cc62708bf5`.

The period-map codomain is the stated plain Scheme Hom, not an Over-Hom subtype. Domain is `VasiuICM.ModularCurveShimura.ComplexShimuraTowerPoints := Quotient fullComplexUniformizationSetoid`. Map and kernel theorem namespace is `VasiuICM.StandardModularPeriodUniformization`.

At M1236 head, `ActualPrincipalThreePeriodComparison.lean` was directly inspected and constructs the actual principal-three Equiv/uniformization. In contrast, M1157–M1158 new K3 alignment/higher finite bijections remain historically reported progress with missing manifests, not recovered acceptance evidence in this audit. The reviewer explicitly withdrew an earlier unqualified statement that the higher finite-bijection gap was verified superseded. Neither result replaces the canonical all-level/fixed-p identification.
