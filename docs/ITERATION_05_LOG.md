# Iteration 5 log

Started 2026-09-29, after iteration 4 closed with `hEP` and `sourceEP` removed from the Va3 6.2.3
chain (`docs/ITERATION_04_LOG.md`).

## Plan

The three remaining wrong-level inputs of the chain, in order of work:

1. **Finite type of the all-level component** (`Va3SourceIntegralComponent.sourceComponent_smooth`).
   Its consumers — descended smoothness, finite type of `descendedToAmbient`, the
   normalization-identity lemmas, the stabilizer action via `extendGenericAction` — move to the
   compact quotient `𝒞_p/ℋ₀` (smoothness) or to healthy regularity (the action, via
   `extendGenericActionOfHealthyRegular`).  First, because it is local to the chain and unblocks
   the other two.
2. **Finite-level group actions** (`P.baseGenericAction`, `J.action`, `H.ambientGenericAction`).
   Translations go through the all-level ambient `𝓜` (`AllLevelHeckeSource`): a map `𝓜₁ ⟶ 𝓜`,
   the descended component mapped into `𝓜`, the finite level reached by the quotient.
3. **Output side**: the compact-quotient EP input `Va3CompactQuotientExtensionPropertyDescent` and
   the old-ICM conclusion of the transfer theorem, restated with `IsFiniteLevelOfICM`.

Discipline (AGENTS.md): probes in `/private/tmp/*Probe.lean`; focused checks; parallel focused
rebuild of the reverse closure of changed modules; R6/R7 regressions not run.

## Progress
