# Fine level-three scheme: normalization, classifying map, functor of points

> Historical donor report, not certification of the current checkout. The
> commands and hashes below describe the author's earlier snapshot; named
> audit files may not be present here. Current status is in PROJECT_STATUS.md
> and CURRENT_FRONTIER.md. Coordinate-marked representability and a transported
> Hopf structure do not yet identify the intrinsic geometric elliptic-family
> functor or its `[3]` kernel. Do not rerun the historical broad build.

## Provenance

* Starting commit (`git rev-parse HEAD` before any edit): `a12977579eccc9e57a3ef1605afb77755e45ac18`.
* Working tree at that point: clean (`git status --porcelain` empty).
* Final commit containing all Lean work of this session:
  `83a51434a3d7bd28a9746369c49e9b55b1dcc777`.  This report was added in the
  immediately following commit.

All work was done on the existing tree; no file was replaced wholesale, and
`ARISTOTLE_SUMMARY.md` was not modified.  The fixed four-milestone taxonomy and the
existing Milestone 3 / Milestone 4 substeps were left untouched: no milestone was
added and no substep was renamed.

## Verification commands and exit codes

```text
python3 scripts/check_source_hygiene.py                                     exit 0
lake build RequestProject                                                   exit 0   (8785 jobs)
lake build RequestProject.Vasiu.LevelThreeNormalForm                        exit 0
lake build RequestProject.Vasiu.StandardModularFineLevelThreeClassifyingMap exit 0
lake build RequestProject.Vasiu.StandardModularFineLevelThreeGroupSchemeBaseChange
                                                                            exit 0
lake build RequestProject.Vasiu.StandardModularFineLevelThreeFineModuli     exit 0
lake build RequestProject.Vasiu.StandardModularFineLevelThreeModuliEquivalence
                                                                            exit 0
lake build RequestProject.Vasiu.StandardModularFineLevelThreeGaloisComponents
                                                                            exit 0
lake build RequestProject.Audit.FineLevelThreeModuliAxioms                  exit 0
```

No `sorry`, `admit`, project-declared `axiom`, `unsafe`, `native_decide` or
`@[implemented_by]` occurs in any new file; the hygiene script checks the whole
intended source tree and passes.

`RequestProject/Audit/FineLevelThreeModuliAxioms.lean` prints `#print axioms` for
every new principal theorem.  Every one of them reports only
`propext`, `Classical.choice`, `Quot.sound`.

## New files

| file | contents |
| --- | --- |
| `RequestProject/Vasiu/LevelThreeNormalForm.lean` | ring-level Deuring normal form and its rigidity |
| `RequestProject/Vasiu/StandardModularFineLevelThreeClassifyingMap.lean` | the classifying map and the pullback identification |
| `RequestProject/Vasiu/StandardModularFineLevelThreeGroupSchemeBaseChange.lean` | arbitrary base change of the level-three basis morphism |
| `RequestProject/Vasiu/StandardModularFineLevelThreeFineModuli.lean` | base change of marked data, the universal marked family, coordinate-ring extensionality |
| `RequestProject/Vasiu/StandardModularFineLevelThreeModuliEquivalence.lean` | the functor-of-points bijection and its naturality |
| `RequestProject/Vasiu/StandardModularFineLevelThreeGaloisComponents.lean` | the cyclotomic component of complex points and its exchange by conjugation |
| `RequestProject/Audit/FineLevelThreeModuliAxioms.lean` | axiom audit |

Two docstrings in existing files were corrected:

* `RequestProject/Vasiu/StandardModularFineLevelThreeGroupScheme.lean` advertised a
  base-change theorem `totalPhi_baseChange` which did **not** exist anywhere in the
  tree.  The docstring now points at the theorems that do exist, and the missing
  base-change statement itself has been proved in the new module.

## Theorem signatures

### Ring-level Deuring normal form (arbitrary commutative ring `A`)

```lean
structure MarkedLevelThree (A : Type*) [CommRing A] where
  W : WeierstrassCurve A
  x₁ y₁ x₂ y₂ : A
  three_isUnit : IsUnit (3 : A)
  delta_isUnit : IsUnit W.Δ
  onCurve₁ : OnCurve W x₁ y₁
  onCurve₂ : OnCurve W x₂ y₂
  tangent₁_isUnit : IsUnit (tangentDen W x₁ y₁)
  tangent₂_isUnit : IsUnit (tangentDen W x₂ y₂)
  xsub_isUnit : IsUnit (x₂ - x₁)
  orderThree₁ : IsOrderThree W x₁ y₁
  orderThree₂ : IsOrderThree W x₂ y₂

theorem MarkedLevelThree.normalize_smul (M : MarkedLevelThree A) :
    M.normalize • M.W
      = normalForm (3 * M.paramC - 1)
          (-3 * M.paramC ^ 2 - M.paramB - 3 * M.paramB * M.paramC)

theorem MarkedLevelThree.normalize_first :
    vcX M.normalize M.x₁ = 0 ∧ vcY M.normalize M.x₁ M.y₁ = 0

theorem MarkedLevelThree.normalize_second :
    vcX M.normalize M.x₂ = M.paramC ∧ vcY M.normalize M.x₂ M.y₂ = M.paramB + M.paramC

theorem MarkedLevelThree.paramRel :
    3 * M.paramB ^ 2 + 3 * M.paramB * M.paramC + M.paramC ^ 2 = 0
theorem MarkedLevelThree.paramCube : M.paramB ^ 3 = (M.paramB + M.paramC) ^ 3
theorem MarkedLevelThree.paramC_isUnit : IsUnit M.paramC
theorem MarkedLevelThree.param_a3_isUnit :
    IsUnit (-3 * M.paramC ^ 2 - M.paramB - 3 * M.paramB * M.paramC)
theorem MarkedLevelThree.param_smooth_isUnit :
    IsUnit ((3 * M.paramC - 1) ^ 3
      - 27 * (-3 * M.paramC ^ 2 - M.paramB - 3 * M.paramB * M.paramC))

theorem MarkedLevelThree.normalize_unique
    (h1x : vcX V M.x₁ = 0) (h1y : vcY V M.x₁ M.y₁ = 0)
    (h2x : vcX V M.x₂ = C) (h2y : vcY V M.x₂ M.y₂ = B + C)
    (hW : V • M.W = normalForm (3 * C - 1) (-3 * C ^ 2 - B - 3 * B * C)) :
    V = M.normalize ∧ C = M.paramC ∧ B = M.paramB
```

`IsOrderThree W x y` is the division-free identity saying that the duplication
formula returns the `x`-coordinate of `(x, y)`; combined with invertibility of the
tangent denominator this is the ring-theoretic form of `2P = -P`.  No hypothesis of
the structure mentions a normalization, a classifying map, a comparison with the
universal family, or the pair `(B, C)`.

### Classifying map and pullback identification (`A` a `ℚ`-algebra)

```lean
def classify (M : MarkedLevelThree A) : CoordinateRing →ₐ[ℚ] A
@[simp] theorem classify_b : classify M b = M.paramB
@[simp] theorem classify_c : classify M c = M.paramC

theorem normalize_eq_map :
    M.normalize • M.W = universalCurve.map (classify M : CoordinateRing →+* A)

theorem classify_firstLevelPoint :
    vcX M.normalize M.x₁ = classify M firstLevelPoint.1 ∧
      vcY M.normalize M.x₁ M.y₁ = classify M firstLevelPoint.2

theorem classify_secondLevelPoint :
    vcX M.normalize M.x₂ = classify M secondLevelPoint.1 ∧
      vcY M.normalize M.x₂ M.y₂ = classify M secondLevelPoint.2
```

### Base change of marked data and of the level-three basis morphism

```lean
def MarkedLevelThree.mapData (φ : A →+* A') (M : MarkedLevelThree A) : MarkedLevelThree A'

theorem MarkedLevelThree.mapData_normalize (M : MarkedLevelThree A) :
    VariableChange.map φ M.normalize = (M.mapData φ).normalize ∧
      φ M.paramC = (M.mapData φ).paramC ∧ φ M.paramB = (M.mapData φ).paramB

theorem totalPhi_baseChange (φ : CoordinateRing →+* R') (z : threeTorsionAlgebra) :
    genTotalPhi (universalTorsionData.mapData φ)
        (genTotalBaseChange universalTorsionData φ z)
      = fun g => φ (totalPhi z g)

theorem totalPhi_baseChange_square :
    (genTotalPhi (universalTorsionData.mapData φ)).comp
        (genTotalBaseChange universalTorsionData φ)
      = (levelFunctionsMap φ).comp totalPhi

instance baseChangedLevelBasisMorphism_isIso : IsIso (baseChangedLevelBasisMorphism φ)

theorem levelBasisMorphism_baseChange_square :
    Spec.map (CommRingCat.ofHom (levelFunctionsMap φ)) ≫ levelBasisMorphism
      = baseChangedLevelBasisMorphism φ
        ≫ Spec.map (CommRingCat.ofHom (genTotalBaseChange universalTorsionData φ))
```

### Functor of points

```lean
def universalMarked : MarkedLevelThree CoordinateRing
theorem universalMarked_paramB : universalMarked.paramB = b
theorem universalMarked_paramC : universalMarked.paramC = c

theorem coordinateRing_algHom_ext (f g : CoordinateRing →ₐ[ℚ] A)
    (hb : f b = g b) (hc : f c = g c) : f = g

def MarkedIso (M M' : MarkedLevelThree A) : Prop
def markedSetoid (A : Type*) [CommRing A] : Setoid (MarkedLevelThree A)

theorem markedIso_iff_classify_eq (M M' : MarkedLevelThree A) :
    MarkedIso M M' ↔ classify M = classify M'

theorem classify_universalMarked_mapData (psi : CoordinateRing →ₐ[ℚ] A) :
    classify (universalMarked.mapData (psi : CoordinateRing →+* A)) = psi

theorem markedIso_universalMarked_mapData (M : MarkedLevelThree A) :
    MarkedIso (universalMarked.mapData (classify M : CoordinateRing →+* A)) M

def moduliEquiv (A : Type*) [CommRing A] [Algebra ℚ A] :
    Quotient (markedSetoid A) ≃ (CoordinateRing →ₐ[ℚ] A)

theorem classify_mapData (M : MarkedLevelThree A) (φ : A →ₐ[ℚ] A') :
    classify (M.mapData (φ : A →+* A')) = φ.comp (classify M)

theorem moduliEquiv_natural (M : MarkedLevelThree A) (φ : A →ₐ[ℚ] A') :
    moduliEquiv A' (Quotient.mk (markedSetoid A') (M.mapData (φ : A →+* A')))
      = φ.comp (moduliEquiv A (Quotient.mk (markedSetoid A) M))
```

`CoordinateRing` is the coordinate ring of the fixed affine `ℚ`-scheme
`StandardModularFineLevelThreeScheme.scheme`, so `moduliEquiv` is a Yoneda statement
for the functor of points of that scheme on `ℚ`-algebras.  No endpoint is of the
form `∀ K [Field K], …`, and no classifying datum is supplied by the caller: the
input of `classify` is a curve and two marked points.

### Cyclotomic component and Galois

```lean
def complexComponent (f : CoordinateRing →+* ℂ) : ℂ := f zeta
theorem complexComponent_eq_pairing (f) :
    complexComponent f = f (levelPairing (1, 0) (0, 1))
theorem complexComponent_cyclotomic (f) :
    complexComponent f ^ 2 + complexComponent f + 1 = 0
theorem complexComponent_conj (f) :
    complexComponent ((starRingEnd ℂ).comp f) = complexComponent f ^ 2
theorem complexComponent_conj_ne (f) :
    complexComponent ((starRingEnd ℂ).comp f) ≠ complexComponent f
theorem exists_two_complexPoints_component_ne :
    ∃ f g : CoordinateRing →+* ℂ, complexComponent f ≠ complexComponent g
```

## Production dependency changes

* `RequestProject/Vasiu/StandardModularFineLevelThreeFineModuli.lean` (and therefore
  the whole moduli chain, up to `…ModuliEquivalence.lean`) imports
  `RequestProject/Vasiu/StandardModularFineLevelThreeGroupSchemeBaseChange.lean`,
  which imports the level-three group-scheme module.  The scheme-level level-three
  structure is thus a genuine dependency of the fine-moduli representability
  statement, not a parallel file.
* No existing production constructor was rewired, and **no named source-data field was
  removed** by this work.  In particular the canonical-model source assumptions listed
  in `CURRENT_FRONTIER.md` are unchanged: the results above are a new, independent
  moduli theorem about the fixed fine level-three scheme, and they have not (yet) been
  threaded into the canonical-model constructors.  This is stated explicitly so the
  work is not mistaken for a discharged source obligation.

## Scope limits, stated explicitly

* `levelBasisMorphism` is a morphism of affine schemes over the fine level-three base
  which is an isomorphism, whose formation now provably commutes with arbitrary base
  change.  A Hopf-algebra (comultiplication/counit/antipode) structure on
  `𝒪(E[3])` and `𝒪((ℤ/3ℤ)²_S)` is **not** constructed here, so "morphism of group
  schemes" is still only available in the fibrewise form
  `fibreSectionAtHom : (ℤ/3ℤ)² →+ E(K)`, which is an injective additive map onto the
  fibrewise three-torsion for every field-valued point.
* The functor-of-points theorem is proved on `ℚ`-algebras, i.e. on affine bases.  No
  fpqc or Zariski descent step is needed for that statement, and none is claimed; the
  extension of `moduliEquiv` to arbitrary (non-affine) base schemes by gluing is not
  formalized.
* The exchange of the two geometric components by Galois is proved on complex points,
  in the form above.  A splitting `CoordinateRing ⊗_ℚ ℚ(ζ₃) ≅ R × R` is not formalized.
* Hecke maps, reciprocity, and transfer statements are untouched.
