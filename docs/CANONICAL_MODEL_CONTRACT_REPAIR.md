# Canonical-Model Contract Repair

Current assessment: 2026-09-05, based on the audit of `4e159af` and the
completed represented-special-pair repair below.
This is a partial repair, not closure of Gate 3D/3E or a new milestone.
Counts remain 12/14 anti-vacuity clauses and 0/17 modular Va3 source fields.

| Finding | Disposition |
| --- | --- |
| HA-01 | Repaired for the standard represented CM pair: actual closed subgroup, rank-two complex splitting, Hodge lift, exact factorization, and identity/scalar exclusion are proved. Arbitrary-special-point torus splitting remains later canonical-model work. |
| HA-02 | Bad law retired. Q(i), its Galois subgroup, arbitrary-coordinate left multiplication, the right-Hecke square, the generic convention adapter, and descent of the actual cocharacter to Q(i) are proved. The FLT finite-abelian Artin theorem is a viable donor, but its 4.28 port, represented reflex norm, and the special-point Galois-action theorem remain open. |
| HA-03 | Scope claims corrected; intrinsic geometric comparisons still open. |
| HA-04 | Pairing/component convention regression proved; intrinsic pairing and connectedness still open. |
| HA-05 | Production assumptions inspected and unchanged; no completion credit. |
| HA-06 | Historical reports labelled; focused checks recorded below, no global audit. |

## Defect And Containment

The former `CanonicalModelSpecialPair` admitted the identity closed subgroup
at every Hodge point. Its all-pairs reciprocity law consequently forced every
adelic-quotient point to be Galois-fixed. The original contract and a proof of
this consequence are preserved only in the namespace
`VasiuICM.CanonicalModelContractRegression` in the focused regression file.
No production module imports that regression. This is an impossible intended
certificate, not inconsistency of Lean or a defect in the copied FLT proofs.

The invalid declarations are removed from the production source. The valid
subgroup fixed-point construction is retained as
`CanonicalModelSubgroupFixedPoint` in a focused module, with modular producer
`StandardModularCanonicalModel.centralizerFixedPoint`. Neither is a special
pair. Removing a bad specification does not discharge a production premise.

## Proved Hodge Factorization

`RationalHodgeDomain` contains a carrier and a rational-point action, but no
represented Hodge morphism. The generic `CanonicalModelComplexIndex` therefore
cannot currently express the required factorization at its actual Hodge point.
The modular development has `ModularCurveSpecialCentralizer.hodgeUniversalHom J`,
the rational centralizer, its real scalar extension, and its real inclusion.
`ModularCurveSpecialPointHodgeFactorization.lean` now constructs
`hodgeToRealCentralizer J hJ` as a bialgebra homomorphism and proves
`hodgeToRealCentralizer_comp`. Its universal Deligne-coordinate matrix is a
linear combination of the identity and J, hence commutes with the rational
centralizer witness. The lift descends through the closed subgroup and scalar
extension; counit and comultiplication compatibility follow through the
surjective inclusion comorphism. This is a proof, not a new source field.

`ModularCurveHodgeNonScalar.lean` evaluates that actual Hodge morphism at the
imaginary Deligne point and recovers J. Since J squared is minus the identity
over R, it cannot be scalar. Thus no factorization through an embedding whose
real image is scalar exists, including the actual identity closed subgroup.
These negative theorems address the audit's counterexamples, but do not yet
test membership in a corrected general special-pair type.

## Represented Standard CM Pair

`ModularCurveCMTorusSplitting.lean` proves the formerly missing bialgebra
isomorphism:

```lean
import RequestProject.Vasiu.ModularCurveCMSpecialPair
import RequestProject.Concrete.SplitTorusBaseChange
namespace VasiuICM
#check CMDirectTorusSplit.rationalTorusComplexSplitting
end VasiuICM
```

For the actual shape matrix `[[a,-b],[b,a]]`, the proof uses eigen-coordinates
`u=a+i*b`, `v=a-i*b`, proves `u*v=det`, extends both directions to Laurent
coordinate algebras, proves the two round trips, and proves counit and
comultiplication compatibility. It then transports the direct quotient across
the rational-to-complex ambient base-change and quotient comparison.

`CanonicalModelSubgroupFixedPoint.lean` defines `RepresentedSpecialPair` using
an actual closed subgroup, an actual complex split-torus bialgebra isomorphism,
and an actual factorization of a represented Hodge morphism. The positive
producer `StandardModularCanonicalModel.standardCMRepresentedSpecialPair`
combines the splitting with `hToRealTorus` and its exact composition theorem.
The weaker indexed centralizer fixed-point object remains separately named and
cannot be promoted without these proofs.

## Proved Standard Cocharacter Field

`ModularCurveCMSpecialReflexField.lean` proves that the Laurent coefficients
of the actual `DeligneComplexSplitting.fromActualHodge` on the rational GL2
matrix generators generate exactly the embedded field `Q(i)`.
`actualHodge_coefficients_minimal` proves minimality among intermediate
fields, not just membership of coefficients. The field is proved finite over
Q using `X^2+1`, and `specialCocharacterField_ne_rational` proves it is not Q.
`specialCocharacter_stabilizer` identifies the matrix's actual stabilizer
with the field's fixing subgroup; `standardCMGaloisEquiv` identifies the
pre-existing CM subgroup with `Aut(C/Q(i))`, with its action unchanged.

The coefficient-field module does not itself construct the descended
cocharacter. That construction is now proved in the next focused module.
The special field for every J, a reflex norm, and an Artin map remain open.
No production reciprocity assumption has disappeared.

## Proved Cocharacter Descent

`ModularCurveCMCocharacterDescent.lean` constructs
`CMCocharacterDescent.descendedCocharacter` as an actual bialgebra morphism
from the multiplicative group over the embedded Q(i) to the exact scalar
extension of `ModularCurveCMSpecialPair.rationalTorus`.
It proves the determinant, counit and comultiplication identities for the
Laurent matrix, kills the base-changed rational defining ideal, and uses the
proved quotient/base-change bialgebra equivalence.
`descendedCocharacter_complex` identifies the resulting pullback with the
actual Hodge cocharacter on the entire rational GL2 coordinate algebra.
The proof uses only `propext`, `Classical.choice`, and `Quot.sound`.
The represented norm in Va3 section 2.7 is the next construction; no Artin or
special-point Galois-action conclusion is inferred from descent alone.

## Reciprocity Specification Still To Implement

Source: Milne, *Introduction to Shimura Varieties*, Definitions 12.5 and 12.8,
printed pages 113-114, and Section 11, equation (59), printed page 107:
https://www.jmilne.org/math/xnotes/svi.pdf.

The corrected statement must use the field of definition E(h) of the special
cocharacter, its embedding into C, the inclusion of the ambient reflex field,
and restriction to E(h)'s maximal abelian extension. Construct the reflex norm
from that cocharacter and use ideles s with Artin(s) equal to the restriction
of sigma. Require algebraicity over E(h)^ab as well as the law
`sigma[h,a] = [h,r_h(s) * a]`. Normalize Artin by geometric Frobenius for a
local uniformizer. Milne's `rec` first uses arithmetic Frobenius; his `art`
in (59), used in Definition 12.8, is its inverse. Va3 Section 2.7 likewise
explicitly specifies geometric Frobenius (`Va3_src/Va3_2003.tex`, lines
941-965). The prior repair note's arithmetic convention was wrong.

Va3 Section 2.8 prints `[h,a*r(tau)]` at lines 986-988, whereas Milne (62)
prints the left factor for the displayed quotient convention used here.
Do not silently attribute the latter formula to Va3 or treat inversion as a
change of multiplication side. An explicit convention comparison with Va3
remains to be justified; the Milne left-factor specification is the working
contract, and it commutes with right Hecke translation.

There is no justification for choosing a homomorphic lift from Galois
automorphisms to torus adeles. The former
`Va3Section27StandardCMReciprocity` was a supplied surjective homomorphism,
not a constructed Artin map with this compatibility. It, its representative
choice, its scheme-side predicate, and its isomorphism transport theorem have
therefore been deleted. Do not resurrect that interface under another name.
Left multiplication commutes with right Hecke translation by associativity.
`standardCMTowerPointAt` now keeps the arbitrary coordinate explicit, and
`leftReciprocity_rightHecke` proves the resulting square without assuming a
reciprocity map.

## FLT Artin Reciprocity Port

The FLT donor does contain a substantive finite-abelian global reciprocity
theorem:

```lean
NumberField.exists_idelicArtinMap_ker_eq_and_surjective_and_eq_finprod_artinFrob_of_isAdmissibleModulusOfDegree_finrank
```

It constructs the idelic Artin map, proves the principal-ideles and norm
kernel formula, proves surjectivity, and identifies adjusted ideles with the
finite product of local `artinFrob` elements. Inspection of
`Def_LanglandsTunnell_ArtinFrobenius` confirms that this `artinFrob` is
`arithFrobAt`, so the Vasiu/Milne geometric-Frobenius map must use the inverse.

This is not yet a drop-in theorem. The exact donor import closure has 328 FLT
modules (61 definitions, 133 theorem wrappers, 134 generated proof modules),
about 94,120 lines, and targets Lean 4.33.1/mathlib commit `db584cd...`; Vasiu
is pinned to Lean/mathlib 4.28.0. Copying that closure wholesale would be an
unreviewed toolchain migration. The standalone repair path is therefore to
port a minimized closure into `RequestProject/External/FLT`, specialize it to
the finite abelian extensions cut out by principal levels over Q(i), and prove
compatibility as levels vary. The inverse arithmetic-to-geometric Frobenius
adapter and the CM reflex-norm map must remain explicit. Constructing those
maps does not prove the CM special-point Galois-action equation: that theorem
must also identify the action on the independently constructed modular model.

The convention adapter itself is now proved in the focused standalone module
`RequestProject.External.FLT.GeometricArtinAdapter`. For every homomorphism
into a commutative Galois group, `geometricReciprocity` applies pointwise
inversion; `geometricReciprocity_ker` and
`geometricReciprocity_surjective` prove that the kernel and surjectivity are
preserved, while `geometricReciprocity_eq_inv_of_eq` converts each arithmetic
Frobenius value to its geometric inverse. This does not assert existence of
the Artin map that will be passed to the adapter.

## Retained Results And Remaining Gaps

- `torusAddEquivCurve` is an additive point-group equivalence, not by its type
  an analytic-space isomorphism or a family comparison.
- `moduliFunctorNatIso` classifies coordinate-marked Weierstrass data over
  rational commutative algebras. The intrinsic elliptic-family functor on
  arbitrary schemes and identification of the transported Hopf group with the
  family's geometric `[3]` kernel remain open.
- The determinant basis has label zeta; the computed Miller expression has
  label zeta squared. Its complex value equals the conjugate component label
  and differs from the ordered determinant label. The five explicit witnesses
  are genuine calculations; `AdmissibleAux` also contains the target polynomial
  identity, so its generic theorem is conditional cancellation.
- Cyclotomic factor splitting does not yet prove geometric connectedness.
- A Q-scheme cannot be base-changed along Q to F_p. An integral presentation
  and generic-fibre comparison remain necessary, as do a cofinal level tower,
  finite-etale transitions, and the Va3 producer.
- Historical donor build reports are not certification of this checkout.
  Missing GitHub checks do not imply a Lean failure. No global audit or full
  project build is required for this correction.

## Next Action

The bounded point-construction bridge is now proved in
`StandardModularMarkedPeriodComparison`: both one-third-period points, the full
three-torsion basis, and a coordinate-ring map with curve and marked-section
equations. Reuse it and descend through the exact principal-level quotient retaining the adelic
marking. This complex-point construction needs no CM assumption and does not
close the canonical-model gate. Preserve the proved CM descent. At the later
arithmetic consumer, construct the reflex norm, identify the required abelian
extension, and select the Artin/CM donor theorems that prove the actual model's
Galois equation. The Artin endpoint alone does not supply class-field existence
or that equation. A correctly stated, explicitly unfilled specification is
legitimate; assuming it is not mathematical progress. Do not restore the
retired contract, import the donor checkout, or reopen closed GL2/PGL2 geometry.

## Focused Verification

Checked locally on 2026-09-04 against parent `4e159af` plus this repair:

- PROBE PASSES: the old-contract obstruction and Miller/component bridge.
- PRODUCTION SOURCE CHECK AND `.olean` REFRESH PASSES:
  `CorrectedPreabelianTransferSourceData`,
  `CanonicalModelSubgroupFixedPoint`, and
  `StandardModularCanonicalModelSpecialPairs`, in that dependency order.
  The large module was certified once, not used for proof search.
- DOWNSTREAM FOCUSED REGRESSION PASSES:
  `lake env lean RequestProject/Audit/CanonicalModelContractRegression.lean`
  and `lake env lean RequestProject/Audit/FineLevelThreePairingOrientationRegression.lean`.
  These preserve their transitive axiom prints: only `propext`,
  `Classical.choice`, and `Quot.sound` appear.
- `bash -n scripts/run_vasiu_target_m.sh` passes. No runner was launched.
- Remaining edits to existing Lean modules are scope comments, not changes
  to their proof bodies. No M1 build, whole-project build or global audit was
  run. This evidence does not certify the unproved replacement contract.

Additional 2026-09-05 checkpoint:

- PROBE PASSES: `HodgeFactorizationProbe`, `HodgeNonScalarProbe`, and
  `CMSpecialReflexProbe`, including the exact actual-Hodge coefficient field.
- PRODUCTION SOURCE CHECK AND `.olean` REFRESH PASSES:
  `ModularCurveSpecialPointHodgeFactorization`, `ModularCurveHodgeNonScalar`,
  and `ModularCurveCMSpecialReflexField`. The large upstream module was not
  recertified. The new proofs are independent of the legacy reciprocity input.
- DOWNSTREAM FOCUSED REGRESSION PASSES: the persistent
  `CanonicalModelContractRegression` includes these new declarations in its
  transitive-axiom checks. Only `propext`, `Classical.choice`, and `Quot.sound`
  appear. The splitting-obligation probe validates only its statement.

Final 2026-09-05 checkpoint:

- PROBE PASSES and PRODUCTION SOURCE CHECK PASSES for the full represented
  complex torus splitting.
- MODULE BUILD / `.olean` REFRESH PASSES for
  `ModularCurveCMTorusSplitting`, `ModularCurveCMReciprocity`, and
  `StandardModularCanonicalModelSpecialPairs`.
- DOWNSTREAM FOCUSED REGRESSION PASSES for
  `CanonicalModelContractRegression`, including the positive represented pair
  and left-reciprocity/right-Hecke theorem. Its printed dependencies remain
  only `propext`, `Classical.choice`, and `Quot.sound`.
- The donor Artin theorem and its proof body were inspected directly from
  `fermats-last-theorem-main.zip`; the 328-module/94,120-line closure was
  measured, not copied or claimed compatible with Lean 4.28.
- PROBE PASSES and PRODUCTION SOURCE CHECK PASSES for
  `External/FLT/GeometricArtinAdapter.lean`.

Cocharacter-descent checkpoint (2026-09-05):

- PROBE PASSES and PRODUCTION SOURCE CHECK PASSES for
  `ModularCurveCMCocharacterDescent.lean`, including the exact rational-torus
  base-change target and the whole-coordinate-algebra comparison.
- The probe's `descendedCocharacter_complex` transitive axiom print contains
  only `propext`, `Classical.choice`, and `Quot.sound`.
- No `.olean` refresh or downstream regression was needed for this new leaf
  module. This check does not certify a reflex norm or CM reciprocity theorem.
