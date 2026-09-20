# Vasiu: Source Requirements Versus Implementation Drift

Date: 2026-09-20. Inspected checkout: `b8ef6aa`, branch `archon-pilot`.

## Verdict

The remaining work is a mixture of genuine unformalized mathematics,
implementation-imposed obligations, and mistaken audit prescriptions.
It is not justified to turn the previous audits' complete repair lists into
an estimate of mathematics required by Vasiu.

Three material corrections follow directly from the sources:

1. Vasiu explicitly constructs the Siegel ambient scheme as an inverse limit
   of finite-level moduli schemes. A blanket normalization-first prohibition
   on that construction is wrong.
2. Level three can be a good finite quotient for the Siegel prime-to-p tower
   when p >= 5. Its failure to have full EP does not, by itself, invalidate
   its use as a finite quotient.
3. GST section 8.2.4 explicitly supplies the postponed D_n^H application for
   p >= 5. The project's advertised target is not left without a source
   argument merely because the older theorem was starred.

These corrections do not establish completion. The current production still
mixes full and finite-level objects, uses a weakened test class, and consumes
substantial conclusions as hypotheses. Those are evidenced discrepancies,
not consequences of trusting an auditor.

## Method And Limits

This is a targeted source-to-declaration trace of the disputed blockers, not
a new repository-wide audit or a theorem-by-theorem certification. I read the
relevant original source passages, current Lean definitions and constructors,
the earlier reports, and the available Git history.

No Lean command, build, semantic gate, or runner was launched. No proof was
changed. Existing reports are preserved; the corrections below supersede
their specified recommendations, not their entire contents.

The classifications distinguish:

- **Source mathematics:** required by the specified source route or conclusion.
- **Implementation drift:** a different object, stronger hypothesis, or weaker
  conclusion than the source calls for.
- **Legitimate packaging:** a conditional statement or proof strategy which is
  not itself a completion theorem.
- **Unresolved:** the evidence does not decide the stronger claim.

## 1. The Ambient Inverse Limit Is Source-Backed

**Source.** In *Good Reductions, Part I*, section 1.1(ii), Vasiu starts with
Mumford's represented schemes A(r,1,N), for N >= 3 prime to p. Level reduction
is finite, etale and surjective. He then defines M_r as their projective limit
and states that it exists as a regular, quasi-compact, formally smooth scheme.
Section 1.1(iii) gives its extension property for regular formally smooth
test schemes. The explanation invokes all prime-to-p levels,
Neron--Ogg--Shafarevich, purity, and uniqueness of abelian-scheme extension.
See [section 1.1](/Users/pencilbard/Downloads/VasiuProject-archon-pilot/references/vasiu/extracted/good-reductions-hodge-I/source.tex:84).

Only afterwards, section 1.4 constructs the Hodge model by normalizing the
schematic closure of its actual generic Shimura variety in that ambient model.
See [section 1.4](/Users/pencilbard/Downloads/VasiuProject-archon-pilot/references/vasiu/extracted/good-reductions-hodge-I/source.tex:198).

**Implementation.** `FullPrimeToPICM` consumes a represented limit and a
levelwise extension clause. The latter concerns projections of maps into the
FULL generic object; it does not assert that every map into a finite-level
generic scheme extends. The construction in
[ProEtaleExtensionPropertyDescent](/Users/pencilbard/Downloads/VasiuProject-archon-pilot/RequestProject/Conditional/ProEtaleExtensionPropertyDescent.lean:140)
is a legitimate limit argument. Its converse proves existence of levelwise
extensions from full EP; uniqueness at finite level additionally needs the
appropriate separatedness/density argument.

**Correction.** Part C of `K_CERT_NORMALIZATION_FIRST_ROUND_REPORT.md` says
the ambient object is not obtained as a limit of an already constructed tower.
The cited source explicitly does this. Its A5/A6 diagnosis of an inherently
reversed dependency is therefore not established. My united report's R3 also
needs this distinction: normalization-first describes the Hodge construction,
not a ban on finite-level construction of its Siegel ambient space.

**Genuine remainder.** Construct the represented ambient tower, identify its
generic fibre correctly, and prove the arithmetic extension clause. A caller
field for that clause is not a proof. Conversely, replacing that field with a
full-EP field, or deleting the limit construction, does not solve the mathematics.

## 2. Level Three Is Not Excluded As A Good Quotient

**Source.** The proof in Part I, section 2.1, explicitly says that M_r is a
pro-finite pro-etale cover of M_r/K(N)^p = A(r,1,N). Its N satisfies N >= 3
and p does not divide N. Thus N = 3 is permitted when p >= 5.
See [the tower comparison](/Users/pencilbard/Downloads/VasiuProject-archon-pilot/references/vasiu/extracted/good-reductions-hodge-I/source.tex:369).

**Implementation.** The actual carrier sets its base level equal to level
three; the generic carrier requires `levelThree <= baseLevel`.
The separate theorem
[not_hasExtensionProperty_modularIntegralLevelThreeModel](/Users/pencilbard/Downloads/VasiuProject-archon-pilot/RequestProject/Vasiu/StandardModularLevelThreeNoExtensionProperty.lean:413)
refutes EP for the particular fixed finite-level model and the admitted test
classes. Its proof uses nonintegral coordinates. This is a declaration
inspection, not a fresh verification of that proof or its moduli interpretation.

**Correction.** The finite quotient's no-EP theorem alone does not justify
moving K(3) out of the good tower region, reversing an inequality, or declaring
the full carrier empty. I withdraw that prescription from R2 of my united
report. The current carrier uses the ADJOINT group and additional
identifications; the Siegel source example does not prove those identifications.
It does disprove a blanket source-level exclusion of K(3).

**Unresolved source tension.** The older Va3 remark 3.2.3.1(6) prints an
EP equivalence for pro-etale covers, while its following proposition
3.2.3.2(a) formulates a finite-quotient extension assertion for extensible
pairs, whose complements have codimension at least two. These must not be
silently equated with extending arbitrary generic maps, whose missing locus
can have codimension one. See
[both older passages](/Users/pencilbard/Downloads/VasiuProject-archon-pilot/Va3_src/Va3_2003.tex:1653).

The combination of that printed equivalence, later tower statements, and
finite-level no-EP reasoning requires further mathematical reconciliation.
This pass does not certify the equivalence in unrestricted form or identify
a definitive erratum. In particular, it does not prescribe formalizing it
just to obtain a desired contradiction.

## 3. Full And Finite-Level Generic Objects Really Differ

**Source.** Va3 3.2.3(1) fixes only the p-adic compact-open subgroup H.
The model has a continuous away-from-p action and an equivariant generic
identification with Sh_H. Its finite quotients appear separately in (2).
See [the definition](/Users/pencilbard/Downloads/VasiuProject-archon-pilot/Va3_src/Va3_2003.tex:1593).

**Implementation.**
[actualModularBoundary](/Users/pencilbard/Downloads/VasiuProject-archon-pilot/RequestProject/Vasiu/StandardModularActualGenericBoundary.lean:373)
ignores the group and level arguments when selecting its generic object.
Its cover/adjoint/target equations hold for arbitrary G and H.
[ModularAmbientPair.fullGenericIso](/Users/pencilbard/Downloads/VasiuProject-archon-pilot/RequestProject/Vasiu/StandardModularVa3AmbientPair.lean:100)
identifies a purported full model's generic fibre with the fixed adjoint generic
object, constructed from finite level three. The field supplies compatibility
over the base, not equivariance with the full generic Hecke action.

**Classification: implementation drift.** This is not merely difficult
elaboration or missing notation. The supplied identification has the wrong
intended target for a full-level claim. Supplying a caller isomorphism does not
prove that the fixed finite object is the required full generic scheme.

**Minimal repair objective.** Prove the correct full generic identification
and its finite-level projections. A restricted fixed-diagram interface is
also legitimate for finite-level results, provided it is not advertised as
the full Shimura functor. No source requires an arbitrary all-object boundary
to be implemented by dummy objects outside that diagram.

## 4. Full EP Is Real; The Current Test Predicate Is Not Its Definition

**Source.** Va3 3.2.1 defines healthiness by extension of abelian schemes over
extensible pairs. Va3 3.2.3(3) tests EP against healthy regular schemes.
WEP and SEP are separately defined in (4).

**Implementation.**
[HealthyRegularTestClass](/Users/pencilbard/Downloads/VasiuProject-archon-pilot/RequestProject/Conditional/IntegralCanonicalModelGeometry.lean:241)
contains an arbitrary predicate and an inclusion of smooth schemes.
`smoothTestClass` chooses just smooth morphisms, and the actual modular
boundary uses it. There is no converse identifying that predicate with the
source class. Normality and the source stability properties do not follow
from the inclusion field.

**Classification: semantic weakening plus genuine missing mathematics.**
Full source EP cannot be obtained by naming a restricted EP theorem differently.
But replacing one record with a larger record of assumed properties is not a
solution either.

**Important correction to N12.** An abstract class parameterized by an
arbitrary commutative ring does not assert Faltings' theorem for every ring.
Its inclusion field is an assumption; `smoothTestClass` satisfies it
definitionally. The problem is claiming source semantics for this class,
not an unconditional false Faltings theorem already proved by Lean.

**Corrected source available.**
[A Purity Theorem for Abelian Schemes](/Users/pencilbard/Downloads/VasiuProject-archon-pilot/references/vasiu/extracted/purity-abelian/source.tex:258)
explicitly identifies the old proof correction and states in Theorem 1.3
that regular formally smooth schemes over an unramified mixed-characteristic
DVR are healthy and p-healthy. Its Proposition 4.1 supplies the indicated
correction. This is a formalization prerequisite, not an unidentified source gap.
Part I's smooth-extension result must not be silently substituted for full EP.

## 5. Source Smoothness Does Not Mean Smoothness Of The Full Limit

**Source.** Va3 3.2.3(2) expresses smoothness through sufficiently small
finite-type quotients and finite-etale transition maps. Part I describes
the full ambient scheme as regular and formally smooth.

**Implementation.**
[TargetMConclusion](/Users/pencilbard/Downloads/VasiuProject-archon-pilot/RequestProject/Vasiu/TargetMSpine.lean:219)
concludes a finite-adelic-level `B.IsIntegralCanonicalModel` and explicitly
`Smooth M2.structureMorphism`.

**Classification: object/statement mismatch if used as the full endpoint.**
Mathlib's scheme-morphism `Smooth` includes local finite presentation.
It is appropriate for the finite quotients; it cannot be substituted for
the source's tower-based smoothness at the full infinite-level object.
This endpoint can be an intermediate theorem, but is not upgraded to the full
source conclusion by attaching a full-object input elsewhere.

## 6. An Ambient ICM Input Is Not Automatically Circular

**Source.** Va3 3.4.1 begins with an existing normal ambient integral model
and derives EP of the normalized Hodge closure from ambient EP.
Va3 6.1.1 explicitly assumes an ambient ICM; 6.1.2 concludes the upper
normalization's ICM and pro-etale geometry.
See [3.4.1](/Users/pencilbard/Downloads/VasiuProject-archon-pilot/Va3_src/Va3_2003.tex:2097) and
[6.1.1--6.1.2](/Users/pencilbard/Downloads/VasiuProject-archon-pilot/Va3_src/Va3_2003.tex:4546).

**Implementation.**
[ActualModularProductionInput](/Users/pencilbard/Downloads/VasiuProject-archon-pilot/RequestProject/Vasiu/StandardModularActualProduction.lean:105)
assumes both `baseModel_isICM` and `coverModel_isICM`.

**Classification.** The base assumption is legitimate for a transfer theorem.
The cover assumption is an undischarged output of the preceding going-up
construction if this producer is claimed to implement that construction.
A downstream theorem may legitimately consume it, but an unconditional
existence claim must eventually supply it.

Therefore the audit's blanket description of both ICM inputs as circular
overstates the defect. The project's end-to-end modular milestone deliberately
requires an ambient producer; that is a project completion requirement,
not an extra hypothesis hidden in Vasiu's transfer theorem.

## 7. Global Etaleness And Whole-Cover Connectedness Are Extra Demands

**Source.** Va3 6.1.2 concludes a pro-etale cover of an OPEN-AND-CLOSED
subscheme of the base-changed ambient model. Va3 6.2.3 selects a component
of the generic image, its stabilizer, and a corresponding open-and-closed
integral subscheme. Geometric connectedness is used after the specified K0
extension. See [6.2.3](/Users/pencilbard/Downloads/VasiuProject-archon-pilot/Va3_src/Va3_2003.tex:4705).

**Implementation.** The same production structure assumes
`Etale coverPresentation.toBase`, surjectivity onto the entire base,
and `ConnectedSpace coverPresentation.model.carrier`.

**Classification: stronger implementation hypotheses, not general source
requirements.** They can be valid special-case conveniences only after
proof at the exact chosen objects. They must not force a proof that the
entire Shimura model is connected, or that every full-level map is an etale
morphism, when the source needs componentwise/pro-etale statements.

Repair the component selection and map factorization before estimating the
cost of proving these stronger hypotheses. This does not eliminate the
genuine component comparison, action, and effective descent mathematics.

## 8. Normalization Lifting Remains Conditional, But Is Not A New Theory

**Source.** Va3 3.4.1 transfers EP to the normalized closure. The local
mathematical mechanism is integrality and normality: images of integral
elements which lie in a normal domain's fraction field lie in the domain,
with gluing and uniqueness on the appropriate generic dense open.

**Implementation.**
[hasExtensionProperty_normalization](/Users/pencilbard/Downloads/VasiuProject-archon-pilot/RequestProject/Conditional/NormalizationFirstExtensionProperty.lean:101)
assumes `NormalizationLiftsHealthyRegular`. The latter is exactly a
unique-lifting statement. The theorem correctly reduces EP to ambient EP
and that statement; it has not proved the lifting statement.

**Classification: legitimate reduction with an undischarged prerequisite.**
The current arbitrary test predicate does not even supply the normality
needed for the source argument.

The local Mathlib file already implements relative normalization and
[normalizationDesc](/Users/pencilbard/Downloads/VasiuProject-archon-pilot/.lake/packages/mathlib/Mathlib/AlgebraicGeometry/Normalization.lean:357).
Its direction matters: it maps the normalization into an integral
factorization. It is not directly the desired map from a normal test scheme
into a normalization. A proof must establish the relevant normal/generic
identification or give the affine integral-closure argument, then glue.
API availability is not a completed proof, but neither is this evidence
that a new general normalization library must be developed.

## 9. The Starred D_n^H Source Gap Is Addressed By GST

**Older source.** Va3's Theorem 2 and 6.1.2 are starred, with explicit
restrictions on the proofs supplied there. The warning is real.

**Target-specific later source.**
[GST section 8.2.4](/Users/pencilbard/Downloads/VasiuProject-archon-pilot/GST_src/ST.tex:2893)
states the normalization/pro-etale/open-and-closed/ICM claim, reduces it
using 8.2.3 and Va3 6.2.3 (or the cited alternate proposition), and explicitly
says that this completes the postponed D_n^H case for n >= 4 and p >= 5.
Its introduction also identifies that application.
The [arXiv abstract](https://arxiv.org/abs/math/0208216) independently
identifies the D_n^H application; the detailed trace here uses the local
full text rather than the abstract.

**Implementation and audit correction.** The roadmap distinguishes modular
A1 M1 from D_n^H M2-DH. The main transfer source file explicitly cites GST
8.2.4, as does its conclusion theorem. Thus N06's statement that no module
cites the later source removing the target restriction is incorrect.
A missing old section number 7.9.3 does not establish that the relevant
argument is unavailable in the held GST version: section 8.2.4 is present.

Do not replace the D_n^H target with an abelian-type theorem of different scope,
or schedule reconstruction of a missing toroidal manuscript solely because
the older bibliography named it.

**Genuine mathematics of this route.** GST 8.2.1--8.2.3 uses toric reciprocity
and lifting, density of reductions of lifted points, canonical lifts with CM,
componentwise bounded 2-primary Galois covers, the local obstruction/purity
argument establishing pro-etaleness, and finite quotient geometry.
Section 8.2.4 then uses the same-derived-group component transfer.
These are source obligations where not already proved at the actual indices.
Their assembly over bare propositions does not formalize their proofs.

This is not a claim that every preabelian case at every prime is settled by
this section. The conclusion here is restricted to the advertised target.

## 10. Several Audit Metrics Are Not Mathematical Requirements

N04 lists `ModelGeometryBoundary.IsIntegralCanonicalModel` as a caller-supplied
zero-clause proposition. At
[its actual definition](/Users/pencilbard/Downloads/VasiuProject-archon-pilot/RequestProject/Conditional/CorrectedPreabelianTransferSourceData.lean:1466)
it is an existential actual generic-fibre isomorphism with
`ICMGeometry.IsIntegralCanonicalModel`. The interpretation is problematic
for the reasons above, but the reported definition is wrong.

Multiple ICM predicates or library roots are not intrinsically contradictory.
Restricted and full properties can coexist. What matters is an honest
statement of scope and proved comparison where a theorem uses one for another.
An import-closure orphan count does not establish wasted mathematics or
measure future proof work.

The generic logical assemblies in `Main.lean` and the GST assembly modules
are not source existence proofs. Their completion labels deserve correction.
But abstract categorical lemmas are legitimate mathematics; the defect is
using them as evidence of a stronger endpoint, not their mere existence.

## 11. What Git History Does And Does Not Establish

On the current branch, the smooth-only test-class choice is already present
in `71d7acc`, the August 28 initial private snapshot. The level-blind actual
generic boundary and the current production input arrive in `f4586eb`,
the September 20 archive merge. The normalization-first addition arrives
in `b8ef6aa`.

Other refs expose older imported history too, but these snapshot boundaries
do not document the originating proof-development decisions.
They do not establish that an elaboration failure or runner action caused
each semantic change. This report diagnoses observable mathematical drift;
it does not claim a proven causal account of the author's or runner's intent.

## 12. Revised Work Assessment

Remove the following from the list of supposedly unavoidable mathematics:

- abandoning the ambient inverse-limit construction;
- excluding level three as a good Siegel quotient merely because it lacks EP;
- proving whole-cover connectedness where the proof selects components;
- proving global etaleness when only pro-etaleness is needed;
- reproducing an unavailable manuscript to obtain the already stated GST
  D_n^H, p >= 5 application;
- unifying every predicate/root module or building an entire general Neron
  model or crystalline library just to satisfy an audit's architecture.

Retain the genuine obligations:

- represented full generic and integral objects, with the correct groups,
  levels, morphisms, Hecke actions and identifications;
- arithmetic extension for the all-level ambient moduli object, including
  the actual test-class semantics;
- normalization and its geometric/extension properties at those objects;
- the source's component selection, comparison, effective descent and
  quotient arguments;
- for full Target M, the missing actual GST density/lifting/purity and D_n^H
  instantiation work, not merely conditional implication lemmas.

The shortest defensible modular route is to reuse the finite-level work,
construct the represented all-level Siegel/modular ambient object, and prove
its arithmetic extension theorem; then apply normalization/transfer to the
actual source objects. A conditional source-exact transfer theorem can
legitimately retain the source ambient ICM hypothesis, but must not be confused
with the project's requested unconditional nonvacuity milestone.

**Bottom line:** the prior workload estimate included unjustified repair
requirements. It should be withdrawn rather than replaced by another precise
cycle count. There is substantial real formalization left, but neither
1071 modules nor 0/17 tells us its duration. First correct the object and
statement mismatches; then estimate the precise remaining proof obligations.
