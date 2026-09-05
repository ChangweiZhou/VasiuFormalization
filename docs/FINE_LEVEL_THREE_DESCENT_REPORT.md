# Fine level-three moduli: Zariski descent, sheaf property, non-reduced bases

> Historical donor report, not certification of the current checkout. Its
> hashes and verification commands refer to the earlier snapshot below.
> Current scope: descent of the project-defined coordinate-marked functor,
> not yet descent/representability of intrinsic elliptic families on schemes.
> PROJECT_STATUS.md and CURRENT_FRONTIER.md control current progress claims.

This report records exactly what was added in this increment, what was verified,
and — equally important — what was **not** achieved.  Documentation and file
names are not evidence; every claim below corresponds to a named Lean theorem
that elaborates with no `sorry`, `admit`, project `axiom`, `unsafe`,
`native_decide`, or `@[implemented_by]`.

## Commit information

* `git rev-parse HEAD` before any edit: `22d13df80e7385a014806d0e67be65af4c33daee`
* working tree before any edit: clean (`git status --porcelain` empty)

## Files added

| file | content |
| --- | --- |
| `RequestProject/Verified/ZariskiAwayDescent.lean` | general commutative algebra: invertibility is Zariski-local |
| `RequestProject/Vasiu/StandardModularFineLevelThreeZariskiDescent.lean` | points from parameters over an arbitrary ring; Zariski gluing of points and of marked families |
| `RequestProject/Vasiu/StandardModularFineLevelThreeNilpotentDeformation.lean` | an explicit non-trivial first-order deformation over the dual numbers |
| `RequestProject/Audit/FineLevelThreeDescentAxioms.lean` | `#print axioms` for every new principal declaration |

## Files modified

| file | change |
| --- | --- |
| `RequestProject/Vasiu/StandardModularFineLevelThreeModuliEquivalence.lean` | added `classify_unique` and `existsUnique_classify` |
| `RequestProject/Vasiu/StandardModularFineLevelThreeModuliFunctor.lean` | now **imports** the Zariski descent module and proves `moduliFunctor_zariski_sheaf` |

The import change is the production dependency change of this increment: the
fine-moduli representability file now depends on the new descent module, and its
new theorem is stated in terms of `moduliFunctor` itself.

## Theorem signatures

```lean
theorem ZariskiAwayDescent.isUnit_of_span_eq_top_of_isUnit_away
    {R : Type*} [CommRing R] (s : Set R) (hs : Ideal.span s = ⊤) (x : R)
    (h : ∀ a : s, IsUnit (algebraMap R (Localization.Away (a : R)) x)) : IsUnit x

def ringParamPoint (hrel : beta ^ 3 = (beta + gamma) ^ 3)
    (hden : IsUnit (ringParamDenominator beta gamma)) : CoordinateRing →ₐ[ℚ] A

theorem ringParamPoint_self (psi : CoordinateRing →ₐ[ℚ] A) :
    ringParamPoint (point_rel psi) (point_paramDen_isUnit psi) = psi

theorem existsUnique_glue_point (s : Set A) (hs : Ideal.span s = ⊤)
    (psi : ∀ a : s, CoordinateRing →ₐ[ℚ] Localization.Away (a : A))
    (hcompat : ∀ a d : s, (awayToAwayRightₐ (a : A) (d : A)).comp (psi a)
      = (awayToAwayLeftₐ (d : A) (a : A)).comp (psi d)) :
    ∃! chi : CoordinateRing →ₐ[ℚ] A, ∀ a : s, (toAwayₐ (a : A)).comp chi = psi a

theorem markedIso_of_localIso (s : Set A) (hs : Ideal.span s = ⊤)
    {M M' : MarkedLevelThree A}
    (h : ∀ a : s, MarkedIso (M.mapData (algebraMap A (Localization.Away (a : A))))
      (M'.mapData (algebraMap A (Localization.Away (a : A))))) : MarkedIso M M'

theorem exists_markedLevelThree_glue (s : Set A) (hs : Ideal.span s = ⊤)
    (M : ∀ a : s, MarkedLevelThree (Localization.Away (a : A)))
    (hcompat : ∀ a d : s, MarkedIso ((M a).mapData (IsLocalization.Away.awayToAwayRight …))
        ((M d).mapData (IsLocalization.Away.awayToAwayLeft …))) :
    ∃ N : MarkedLevelThree A, ∀ a : s,
      MarkedIso (N.mapData (algebraMap A (Localization.Away (a : A)))) (M a)

theorem moduliFunctor_zariski_sheaf (s : Set A) (hs : Ideal.span s = ⊤)
    (x : ∀ a : s, moduliFunctor.obj (awayObj (a : A)))
    (hx : ∀ a d : s, moduliFunctor.map (awayRightHom (a : A) (d : A)) (x a)
      = moduliFunctor.map (awayLeftHom (d : A) (a : A)) (x d)) :
    ∃! y : moduliFunctor.obj (CommAlgCat.of ℚ A),
      ∀ a : s, moduliFunctor.map (awayHom (a : A)) y = x a

theorem existsUnique_classify (M : MarkedLevelThree A) :
    ∃! psi : CoordinateRing →ₐ[ℚ] A,
      MarkedIso (universalMarked.mapData (psi : CoordinateRing →+* A)) M

theorem cube_rel_of_sq_zero {D : Type*} [CommRing D] (x y u v n : D)
    (hn : n * n = 0) (hxy : x ^ 3 = (x + y) ^ 3)
    (huv : x ^ 2 * u = (x + y) ^ 2 * (u + v)) :
    (x + u * n) ^ 3 = ((x + u * n) + (y + v * n)) ^ 3

theorem epsPoint_reduction :
    (TrivSqZeroExt.fstHom ℚ CoordinateRing CoordinateRing).comp epsPoint
      = AlgHom.id ℚ CoordinateRing

theorem epsPoint_ne_trivial : epsPoint ≠ trivialPoint

theorem epsMarked_not_markedIso : ¬ MarkedIso epsMarked trivialMarked
```

## Relation to what already existed

Before this increment the tree already contained, and this increment **reuses
rather than duplicates**:

* rigidity of marked isomorphisms and triviality of marked automorphisms
  (`markedIso_variableChange_eq`, `markedIso_variableChange_unique`,
  `markedIso_self_eq_one` in
  `RequestProject/Vasiu/StandardModularFineLevelThreeDescent.lean`);
* fpqc descent along a single faithfully flat extension
  (`exists_unique_marked_descent`, same file), through the Amitsur equalizer of
  `RequestProject/Verified/FaithfullyFlatAmitsur.lean`;
* the field-valued parameter homomorphism `paramHom`
  (`…FineLevelThreeTorsion.lean`, `…FieldClassification.lean`).

New here: the local-to-global unit criterion; the construction of a point of the
fixed scheme from parameters **over an arbitrary commutative ring** (previously
only over a field); Zariski gluing with the classical overlaps `A[1/ab]`, which
is not an instance of the single-extension fpqc statement as formalized; the
sheaf property of the moduli **functor** inside the representability file; the
`∃!` form of the classifying map; and the explicit non-reduced witness.

## Verification

Commands run at the end of the increment, from the project root:

```
python scripts/check_source_hygiene.py     # exit 0
lake build RequestProject                  # exit 0
lake env lean RequestProject/Verified/ZariskiAwayDescent.lean                            # exit 0
lake env lean RequestProject/Vasiu/StandardModularFineLevelThreeZariskiDescent.lean      # exit 0
lake env lean RequestProject/Vasiu/StandardModularFineLevelThreeModuliEquivalence.lean   # exit 0
lake env lean RequestProject/Vasiu/StandardModularFineLevelThreeModuliFunctor.lean       # exit 0
lake env lean RequestProject/Vasiu/StandardModularFineLevelThreeNilpotentDeformation.lean# exit 0
lake env lean RequestProject/Audit/FineLevelThreeDescentAxioms.lean                      # exit 0
```

`RequestProject/Audit/FineLevelThreeDescentAxioms.lean` prints the axiom
dependencies of every new principal declaration; each reports only `propext`,
`Classical.choice`, `Quot.sound` (`cube_rel_of_sq_zero` uses only `propext` and
`Quot.sound`).

## What is *not* done

* No milestone is claimed complete, no milestone was added, and no substep was
  renamed.
* **Nothing about the complex uniformization** at
  `StandardModularCanonicalModel.principalComplexIndex` was proved here.  The
  adelic double quotient, the marked-curve construction from a Hodge/adelic
  point, the determinant/Weil-pairing component and the
  `CanonicalModelAlgebraicUniformization` endpoint are untouched, and
  surjectivity of the lattice `j`-invariant remains open.
* No source-data field was removed and no production constructor of the
  canonical-model chain was rewired: the canonical-model source assumptions in
  `CURRENT_FRONTIER.md` are unchanged.  The only production dependency change is
  the one recorded above, inside the fine level-three moduli chain.
* The moduli functor is still defined on affine bases (commutative
  `ℚ`-algebras).  Descent to non-affine bases would additionally require a
  scheme-level notion of marked family and a gluing of the classifying
  morphisms; only the affine sheaf condition is proved here.
* Nothing new was proved about the Weil pairing or the group-scheme structure of
  `E[3]` in this increment.
