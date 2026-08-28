# M-CRYS 6G-R — module vector groups over finite projective modules

Round 6G-R repairs the two defects of the partial round 6G:

1. `RequestProject/Crystalline/ModuleVectorGroupBaseChange.lean` carried a real
   `sorry` (and, in fact, did not compile at all), while its module
   documentation advertised a base-change isomorphism that had never been
   constructed;
2. the source-facing relative-`H¹` classification datum required its
   representing module to carry a **global finite basis**, which is not the
   Mazur–Messing hypothesis: over an affine base a finite locally free module is
   a finitely generated **projective** module.

Everything below is proved; the round adds no hypothesis, axiom or `sorry`.

## §1 The hidden `sorry` is eliminated

`RequestProject/Crystalline/ModuleVectorGroupBaseChange.lean` was rewritten.  It
now compiles standalone with no error and no warning.

```lean
theorem gammaOver_restrictBase (Y : Over (Spec R')) :
    gammaOver (restrictBase R Y)
      = CommRingCat.ofHom (algebraMap R R') ≫ gammaOver Y
```

is proved from the actual definitions of `gammaOver`, `restrictBase`, `specAlg`
and `Spec.map`, via `specHomEquiv_comp_specMap`.  No axiom and no
conclusion-carrying helper was introduced; the companion
`gammaOver_restrictBase_apply` records the induced statement on elements.

Besides the `sorry`, the file contained three genuine elaboration errors, so it
had never been part of a successful build.  This is the discrepancy that §7
below makes impossible to repeat.

## §2 The actual base-change theorem

For a base change `jm : M → M'` of `R`-modules along `R → R'`
(`IsBaseChange R' jm`), the file constructs the actual isomorphism of group
schemes

```text
V(M) ×_{Spec R} Spec R' ≅ V(M')
```

as the following chain of actual data:

* the point comparison `restrPt` / `extPt`, with `pts_ext_of_jm`,
  `restrPt_extPt`, `extPt_restrPt`, `extPt_zero`, `extPt_add`,
  `ptsPullback_restrPt`, `ptsPullback_extPt`;
* the actual morphism of schemes `baseChangeOverHom` over `Spec R'`, with the
  actual inverse `baseChangeOverInv` and both composite identities;
* `isIso_baseChangeOverHom`, and the group-law compatibility
  `instance isMonHom_baseChangeOverHom` (proved through
  `toPts_comp_baseChangeOverHom` and injectivity of `ptsEquiv`);
* `ModuleVectorGroup.baseChangeIsoModule` — the resulting actual
  `GroupSchemeIsoOver` between the base change of `moduleVectorGroup R M` and
  `moduleVectorGroup R' M'`;
* `VasiuICM.isVectorGroup_baseChange_moduleVectorGroup` — the base change of
  `V(M)` is a vector group as soon as `M'` is finite free.

This is a genuine scheme-level isomorphism of group schemes, not a natural
bijection of points.

## §3 Localization

`RequestProject/Crystalline/ModuleVectorGroupProjective.lean` §1 instantiates
§2 at `R → R_f`, `M → M_f`:

* `awayRing`, `awayModule`, `isBaseChange_awayModule`;
* `ModuleVectorGroup.localizationIsoModule` — the actual group-scheme
  isomorphism `V(M) ×_{Spec R} Spec R_f ≅ V(M_f)`;
* `isVectorGroup_baseChange_away` — the base change of `V(M)` to `Spec R_f` is a
  vector group whenever `M_f` is finite free.

## §4 Local vector-group structure for finite projective modules

`exists_spanning_family_free_localizations` produces, for a finitely generated
projective `R`-module `M`, a finite family `s : Finset R` spanning the unit
ideal such that every `M_{s i}` is finite free.  The proof uses the pinned
Mathlib API `Module.finitePresentation_of_projective`,
`Module.freeLocus_eq_univ_iff` and
`Module.FinitePresentation.exists_free_localizedModule_powers`, together with
`Ideal.exists_le_maximal` to turn pointwise freeness into a spanning family.

With the basic-open cover `Scheme.affineOpenCoverOfSpanRangeEqTop` and §3 this
gives the public theorem

```lean
theorem isVectorGroupLocally_moduleVectorGroup
    (R : CommRingCat.{u}) (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] :
    IsVectorGroupLocally (moduleVectorGroup R M)
```

No global basis occurs.

## §5 The actual locally free object

```lean
def locallyFreeVectorGroupOfFiniteProjective (R : CommRingCat.{u}) (M : Type u)
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    LocallyFreeVectorGroup (Spec R)
```

packages `moduleVectorGroup R M` with the theorem of §4.  The earlier
constructors remain valid specializations, definitionally:

* `locallyFreeVectorGroupOfFinFree_eq`,
* `locallyFreeVectorGroupOfBasis_eq`,

both proved by `rfl`.

## §6 The corrected `H¹` datum

`RequestProject/Crystalline/AbelianExtVecH1ProjectiveModule.lean` introduces

```lean
structure RelativeH1ProjectiveModuleDatum (A : CommGroupSchemeOver (Spec R))
```

whose representing module `N` is an arbitrary finitely generated projective
`R`-module and whose representing object is the constructed vector group
`V(N) = Spec Sym_R(N)` of §5.  All formal consequences are reproved for it:

* `RelativeH1ProjectiveModuleDatum.K`, `K_toGroup`, `K_carrier`;
* `universalExtension`;
* `extVecRepresentationLocallyFree`;
* `mazurMessingRepresentabilityTheoremLocallyFree'`;
* `isUniversal_universalExtension`;
* the abelian bridge
  `abelianSchemeUniversalVectorExtensionExists_of_h1ProjectiveModule`.

The old free-module datum survives only as a specialization:
`RelativeH1FreeModuleDatum.toProjectiveDatum`, with `toProjectiveDatum_N` and
`toProjectiveDatum_K` proved by `rfl`.

## §7 Repository-wide source hygiene

The defect that let an unimported module carry a `sorry` is fixed in two ways.

* **The gate runner now builds the whole project.**
  `scripts/run_semantic_gates.sh` runs a bare `lake build`, whose default target
  glob `RequestProject.+` covers every module, before building the gate modules.
  An orphan module that does not compile, or that carries a `sorry`, now breaks
  the gate run.
* **A new failing-closed source audit**, `scripts/check_source_hygiene.py`,
  invoked by the gate runner and writing `AUDIT/source_hygiene.txt`:
  * *Audit A* strips comments (including nested block comments and doc
    comments) and string literals from every `RequestProject/**/*.lean` file —
    imported or not — and reports genuine occurrences of `sorry`, `admit`,
    `axiom`, `unsafe`, `native_decide`, `@[implemented_by]`.  Prose that merely
    mentions those words is not a false positive.
  * *Audit B* reads the `## Main declarations` section of each module docstring
    and reports every qualified name advertised there that is declared neither
    in that module nor anywhere else in the project or its pinned dependencies.
    This is exactly the failure mode of `ModuleVectorGroupBaseChange.lean`,
    which advertised `baseChangeIsoModule` while no such declaration existed.
    Names that exist elsewhere are reported as informational notes.
  * `python3 scripts/check_source_hygiene.py --selftest` plants both defects and
    a benign look-alike, and fails if the audits do not fire on the former or do
    fire on the latter.  The gate runner runs the self-test before the audit.

Running the audit over the current tree reports **zero forbidden tokens** and
**zero absent advertised declarations**.

## Hostile-audit guards

`RequestProject/Audit/ModuleVectorGroupProjectiveGuards.lean` fails the build if

* `baseChangeIsoModule` stops being an actual scheme isomorphism with an actual
  inverse and group-law compatibility;
* `isVectorGroupLocally_moduleVectorGroup` stops being stated for finite
  projective modules, or acquires a freeness hypothesis;
* the projective datum's representing object stops being `Spec Sym_R(N)`;
* the free datum stops being a specialization of the projective one;
* the round-6G-R cone acquires a forbidden dependency
  (`LocallyFreeVectorGroupsAreFree`, blanket rigidity, the quarantined dual
  abelian candidate, `Hom`-into-Witt) or a nonstandard axiom.

## Acceptance criterion

```text
finite projective R-module M
  ↓  moduleVectorGroup R M = Spec Sym_R(M)
  ↓  baseChangeIsoModule : V(M) ×_{Spec R} Spec R' ≅ V(M')
  ↓  localizationIsoModule + exists_spanning_family_free_localizations
  ↓  isVectorGroupLocally_moduleVectorGroup
  ↓  locallyFreeVectorGroupOfFiniteProjective : LocallyFreeVectorGroup (Spec R)
  ↓  RelativeH1ProjectiveModuleDatum
```

is closed, and the source-facing `H¹` datum no longer requires a global basis.

## What round 6G-R does *not* do

The four source boundaries listed for the following rounds are untouched:
effectivity of the contracted-product quotient (6H), `Hom(A, V) = 0` /
proper constancy (6I), and the genuine relative-`H¹` classification of vector
extensions (6J).  In particular `RelativeH1ProjectiveModuleDatum` is still an
*input* datum, not a theorem; supplying it is the task of round 6J.
