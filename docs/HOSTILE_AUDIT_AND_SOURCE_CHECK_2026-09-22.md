# Hostile audit, source check and work estimate — 2026-09-22

HEAD audited: `c815593`. No builds were run; findings come from reading the Lean
definitions and the sources (`Va3_src/Va3_2003.tex`, `GST_src/ST.tex`, and the
later Vasiu papers named in §3). Items marked "argument" are mathematical, not
compiled refutations.

## 1. Bottom line

The live M1 endpoint cannot be instantiated with the real modular data. Its target
asserts an extension property (EP) at a finite level, which the repo itself shows
fails for modular curves, and several of its inputs are false for the real objects.
The root cause is a Lean ICM predicate that puts Mathlib `Smooth` (forcing finite
type) and EP on one object, justified by Va3 3.2.3.1 6), a remark whose descent half
is false. Nothing added in the last two sessions is wired into the endpoint.

## 2. Findings

### Critical

1. **M1 target asserts finite-level EP.** `TargetMConclusion`
   (`RequestProject/Vasiu/TargetMSpine.lean:248`) requires
   `B.IsIntegralCanonicalModel … targetFiniteAdelicLevel … M₂`, which bundles
   `extensionProperty` (`IntegralCanonicalModelGeometry.lean:367`) for the smooth test
   class. The repo's own witness (`StandardModularLevelThreeNoExtensionProperty.lean:413`,
   multiplicative reduction) works at every finite level of a non-compact modular
   curve; `M₂` is quasi-compact. So the target is false for real data (argument). The
   docstring at `TargetMSpine.lean:225` ("valid finite-level geometry") is wrong.
2. **Endpoint inputs false for real data** (`StandardModularActualPrimeToPProduction.lean`):
   - `hep` (l.107): EP of the finite quotient `𝓜/K(N)^p`. TASK_STATE.md:423's claim that
     the refuted finite-level EP is gone from the production path is false; it moved
     from level 3 to level N. (At N = 3 the carrier is empty anyway: `witness_moves`
     contradicts K(3)-invariance.)
   - `coverModel_isICM` (l.133): same problem for the level-3 GL(2) cover.
   - `fullGenericIso` (l.58) and `e` (l.103) both identify a generic fibre with
     `Spec adjointSubalgebra` (`StandardModularAdjointGenericObject.lean:217`), one
     level-3 curve: the all-level generic fibre and the level-N one are claimed
     isomorphic to the same finite-level curve.
3. **Source carrier restates the conclusion and is uninhabited.**
   `ActualModularPrimeToPSource` (`StandardModularActualPrimeToPCarrier.lean:124`) and
   `ActualModularPrimeToPTowerSource` (`StandardModularActualPrimeToPTower.lean:122`)
   take every Va3 3.2.3 clause as a field; nothing constructs either.

### High

4. **Recent work unwired.** `FullGenericPresentation`, `IsFullPrimeToPHeckeAction`,
   `FullPrimeToPSourceConclusion`, `hasExtensionProperty_of_exists`,
   `IsFlatReducedTestClass`, `normalizationLiftsHealthyRegular_of_extends`,
   `isSmoothLevelTower_of_baseLevel`, `ofFiniteEtale`,
   `hasExtensionProperty_iff_bijective` have no consumers outside their own files.
   "Checkpoint A complete" was overstated.
5. **Inverse limit assumes the hard part.** `realizationBelow`
   (`AffineLevelTowerRealization.lean:72`) takes `hsurj`/`hflat` for every limit cone;
   commit `bb4bf66`'s "faithful flatness proved" rests on assumed flatness. Both
   statements are true (Mathlib gaps).
6. **Smooth-class EP labelled as Va3 3.2.3 3).** Boundary test class and
   `levelwiseExtension` (`…Carrier.lean:152`) use `smoothTestClass`; only
   healthy-regular EP ⟹ smooth EP is proved.
7. **Level-blind generic object.** `genericShimuraVariety_indep_of_group_and_level`
   (`StandardModularFixedDiagramScope.lean:59`) is `rfl`; the finite-level arguments of
   the endpoint are inert.

### Medium

8. Five files (e.g. `HodgeCoverTheory.lean:45`) cite the deleted
   `Audit/GateTests.lean` as a build guard.
9. `IsFlatReducedTestClass` has no instance, not even for `smoothTestClass`.
10. Connectedness hypothesis in `LevelTowerSurjectivity` / `FiniteEtaleTowerOfFinite`
    is not a source fact (finite-level Shimura varieties are not geometrically
    connected in general); surjectivity should come from the quotient projections.
11. Process: two whole-project `lake build`s were run last session (now forbidden by
    AGENTS.md); PROJECT_STATUS and commit `c815593` disagree about whether one ran;
    README cites roadmap Revision 5.10.

### Clean

No `sorry`/`axiom`/`native_decide`/`implemented_by`/`unsafe`; retired audit subsystem
not recreated; cofinality proof is a real compactness argument; the level-3 no-EP
theorem is a genuine negative result. Not audited: Hodge, AE3, crystalline branches.

## 3. Source check

What the source says: an ICM is the all-level object (Va3 3.2.3 1), 6), l.1593);
finite quotients are only smooth of finite type (3.2.3 2)) and get only an
extension property over extensible pairs (3.2.3.2 a), l.1663). GST 8.2.3/8.2.4
(l.2887, l.2893) and Va3 6.2.3 (l.4705) keep EP on all-level objects.

| # | Issue | Classification |
|---|---|---|
| 1 | Finite-level ICM with EP in M1 target | Semantic drift |
| 2a | `hep` | Semantic drift |
| 2b | `coverModel_isICM` | Semantic drift |
| 2c | `fullGenericIso` / `e` to one level-3 curve | Semantic drift |
| 3 | Carrier uninhabited | Formalization gap (+ packaging) |
| 4 | Unwired interfaces | Implementation issue |
| 5 | `hsurj`/`hflat` | Formalization gap (Mathlib) |
| 6 | Smooth-class EP labelled 3.2.3 3) | Semantic drift + formalization gap |
| 7 | Level-blind generic object | Semantic drift |
| 8 | Stale guard docstrings | Implementation issue |
| 9 | No `IsFlatReducedTestClass` instance | Formalization gap (small) |
| 10 | Connectedness hypothesis | Implementation issue |
| 11 | Process/docs | Implementation issue |
| S1 | Va3 3.2.3.1 6) "EP iff" along pro-étale covers | Genuine mathematical gap in the source |

### S1 in detail

- **Statement** (`Va3_2003.tex:1653`): for a pro-étale cover Y₁ → Y, Y₁ has EP iff Y has.
- **Ascent true**; **descent false**: `𝓜 → 𝓜/K(3)^p` is a pro-étale cover, `𝓜` has EP,
  the quotient does not (repo's level-3 theorem). Lifting needs an infinitely ramified
  extension, after which the test scheme is not healthy regular.
- **Fix**: descent holds when the cover trivializes on components after an étale
  extension of the base ring (Va3 6.2.3 via 3.2.2 4) B); unitary paper l.524); for
  finite quotients use 3.2.3.2 a).
- **Versions**: math/0307098 has only v1 (8 Jul 2003) = our local copy. The errata
  appendix E.1–E.8 of *Integral canonical models of unitary Shimura varieties*
  (Asian J. Math. 2008, math/0505507) does not mention it, and cites it twice in valid
  forms. The 2008 survey (0811.2970) and Good Reductions I (0707.1668) do not restate
  it; GR I keeps EP on the all-level model only.
- **Crucial?** Not for Vasiu (no load-bearing use found). **Yes for this repo**:
  `Va3ProEtaleExtensionPropertyDescent` (`Va3ComponentNormalization.lean:1742`)
  encodes it; `compactQuotient_extensionProperty` (l.1808) puts EP on the finite
  quotient `C_p/𝒽₀`; the corrected producer takes this as caller field `T`
  (`StandardModularVa3CorrectedProducer.lean:252`), false at the nontrivial level.
  Va3 6.2.3's proof needs EP only on `𝒞_p`. Fixing it reopens one field of the Va3
  6.2.3 package previously marked closed.
- Also: Va3 3.2.17 Step B (Faltings) was wrong; corrected in Vasiu, *A purity theorem
  for abelian schemes*, Michigan Math. J. 52 (2004), and incorporated in our copy.
  `healthy_of_smooth` should cite the 2004 paper.

## 4. Work estimate

Units: person-time, one experienced Lean + AG formalizer.

| Tier | Items | Cumulative | Result |
|---|---|---|---|
| A | 4, 6a (relabel), 8, 9, 10, 11 | 2–3 weeks | Claims match code |
| B | 1, 2a–c, 7, S1 (ICM retype: ~86 files / ~39k lines affected, ~8–12k rewritten) | 3–6 months | Statements satisfiable by real data; M1 conditional |
| C | 3 (port 2–5 mo; N ∣ M forgetting 1–3 mo; action 1–2 mo; all-level EP 3–6 mo), 5 (2–4 wk) | 1–2 person-years | M1 proved for modular pilot, smooth-class EP |
| D | 6b healthy class + purity (+ optional 3.2.3.2 a)) | 1.3–2.7 person-years | Source-faithful EP |

Critical path is item 3; with 2–3 people, ~9–14 months elapsed. Numbers move if the
FLT donor proves integral smoothness of its level packages, if the transfer re-proof
can reuse finite-level lemmas, or with 4.33 → 4.28 backport friction. Excluded: the
known `IsReductive` and unconstrained-boundary defects, non-modular branches.
