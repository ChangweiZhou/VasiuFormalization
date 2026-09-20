# K-CERT rescue round — Part A: donor audit of the pinned FLT snapshot

Donor: `anthropics/fermats-last-theorem`, commit
`aa2d8b34692b16c70f699536de0d8e75b9a3e9ef` (verified: this commit is the
repository `HEAD`/`main` at audit time).  Donor toolchain: `leanprover/lean4:v4.33.1`
with Mathlib `v4.33.0`.  This project: Lean **4.28.0**, Mathlib **v4.28.0**.

Unlike the earlier audit recorded in `FLT_FULL_LEVEL_PRODUCER_AUDIT.md` — which
could only report that the donor tree was unavailable in the environment — this
round inspected the actual donor tree (1450 `Definitions/`, 29511 `Theorems/`,
and the `P2M/Sol/` proof modules).  Every dependency-closure figure below was
computed mechanically: the transitive closure of the donor's own `import`s
(ignoring `Mathlib`), counted in modules and source lines.

## A.1 Files inspected

| donor file | content | closure |
| --- | --- | --- |
| `Definitions/Def_ModularCurve_LevelModuliPackage.lean` | `ModularCurve.LevelModuliDatum`, `ProblemAut`, `SemilinearProblemAut`, `LevelModuliPackage` | 1 module, 127 lines, `import Mathlib` only |
| `Definitions/Def_ModularCurve_LevelModuliPackageAbs.lean` | `ModularCurve.LevelModuliPackageAbs` with the genuine representability property, `classify`, `map_classify`, `classify_unique` | 2 modules, 169 lines |
| `Theorems/Thm_ModularCurve_FullLevel_exists_levelModuliPackageAbs_restrictScalars_gamma0Pow.lean` | base change of a representing package along `A₀ → A`, with the compatibility of classifying maps | 30 modules, 5 534 lines |
| `Theorems/Thm_ModularCurve_FullLevel_exists_levelModuliPackageAbs_trivial_of_isUnit_two_three_gamma0Pow.lean` | **existence** of a representing package for the `Γ₀`-power × level-`ℓ` moduli datum over a Noetherian base in which `2, 3, ℓ, N` are invertible, with `Algebra.FiniteType` and integrality over `A[j₀]` | 189 modules, 29 394 lines |
| `Theorems/Thm_ModularCurve_FullLevel_smooth_tensorProduct_levelModuliPackageAbs_gamma0Pow_of_isFractionRing.lean` | full-level smoothness of the represented model after base change to the fraction field | 581 modules, 100 204 lines |
| `Theorems/Thm_ModularCurve_FullLevel_gl2Laws_of_not_dvd.lean` | `ModularCurve.FullLevel.GL2Laws q M'` for `q ∤ M'` (the relabelling laws) | 100 modules, 37 126 lines |
| `Theorems/Thm_ModularCurve_FullLevel_*levelAutBar*` (≈ 10 files) | level-automorphism/relabelling identities, `q`-expansion normalisations | each inside the `gl2Laws` closure or larger |
| `Theorems/Thm_GoodReductionJacobian_RelativeGroupLaw_exists_neronModelPropertyBundle_genericFibre_iso_of_abelianSchemePropertyBundle_of_henselianLocalRing.lean` | existence of the Néron model of an abelian scheme over a henselian DVR | 578 modules, 91 074 lines |
| `Theorems/Thm_GoodReductionJacobian_RelativeGroupLaw_exists_injective_specialize_isTorsionPoint_of_isUnramifiedAt.lean` | injectivity of specialisation on prime-to-residue-characteristic torsion at an unramified prime (the Néron–Ogg–Šafarevič mechanism) | 22 modules, 3 668 lines |
| `Definitions/Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier.lean`, `Def_AlgebraicGeometry_NeronModelUniquenessUpToIsomorphism.lean`, `Def_ModularCurve_JHNeronObjectAtP.lean` | Néron-model infrastructure | inside the two closures above |

There is no `NeronOggShafarevich` namespace in the donor; the corresponding
content is the `GoodReductionJacobian` / `NeronModelInfra` material listed above.

Two further structural facts about the donor matter for any port:

* every `Theorems/…` file is a one-line wrapper `by p2m_exact_reverting
  @_root_.P2MW.S_….solution`, so porting a theorem means porting its
  `P2M/Sol/S_….lean` proof module **and** `P2M/Util.lean` (127 lines, a custom
  elaborator);
* the donor's `Theorems/` files carry long `attribute [-instance]` /
  `attribute [-simp]` preambles referring to Mathlib-4.33 instance names, which
  do not all exist in Mathlib 4.28.

## A.2 Required K-CERT clause → donor theorem → closure → adapter

| required K-CERT clause | donor theorem | minimal closure | adapter needed | verdict this round |
| --- | --- | --- | --- | --- |
| representability interface for a finite level (Part B) | `ModularCurve.LevelModuliPackageAbs` (+ `LevelModuliDatum`) | 2 modules, 169 lines, Mathlib-only | rename into project namespace; drop the semilinear twist block | **PORTED** — `RequestProject/External/FLT/LevelModuliPackage.lean` |
| existence of the finite integral model `M_N` (Part B 1–4) | `FullLevel.exists_levelModuliPackageAbs_trivial_of_isUnit_two_three_gamma0Pow` | 189 modules, 29 394 lines | needs the donor `WeierstrassCurve`/`ModularCurve` moduli stack, `P2M/Util`, and Mathlib-4.33 API | not ported (size + toolchain gap) |
| the model over `O_(v)` and its base changes (Part B 2) | `FullLevel.exists_levelModuliPackageAbs_restrictScalars_gamma0Pow` | 30 modules, 5 534 lines | same donor moduli data as the row above; the theorem *consumes* a package, it does not produce one | not ported |
| smoothness / finite type of `M_N` (Part B 4) | `FullLevel.smooth_tensorProduct_levelModuliPackageAbs_gamma0Pow_of_isFractionRing` | 581 modules, 100 204 lines | full donor curve-geometry stack | not ported |
| transition maps `M_M ⟶ M_N` from forgetting level structure (Part C, identity/composition) | — (the donor has no level-forgetting functor as such; the relabelling laws `gl2Laws_of_not_dvd`, `levelAutBar_*` act *within* a level) | `gl2Laws`: 100 modules, 37 126 lines | not needed for the formal part | **CONSTRUCTED HERE** from the ported representability property: `RequestProject/Concrete/LevelModuliTower.lean` (`levelHom`, `levelHom_id`, `levelHom_comp`) |
| finiteness/étaleness/surjectivity of the transitions (Part C) | donor curve geometry, inside the smoothness closure | ≥ 581 modules | full port | not ported |
| Hecke action on the tower (Part H, route 1) | `FullLevel.gl2Laws_of_not_dvd` + `levelAutBar` composition results | 100 modules, 37 126 lines | would also need the identification of the donor's level object with this project's fixed level-three presentation | not ported |
| `levelwiseExtension` (Part I) | `GoodReductionJacobian.RelativeGroupLaw.exists_neronModelPropertyBundle_genericFibre_iso_…` and `…exists_injective_specialize_isTorsionPoint_of_isUnramifiedAt` | 578 modules / 91 074 lines, resp. 22 modules / 3 668 lines | the small torsion-specialisation theorem is about points of a relative group law with a Néron model, not about the extension of level structures on the modular tower; the bridge is the missing piece | not ported |

## A.3 What was actually ported

`RequestProject/External/FLT/LevelModuliPackage.lean` — the two-module
representability closure (`LevelModuliDatum`, `ProblemAut`,
`LevelModuliPackageAbs`, `classify`, `map_classify`, `classify_unique`, plus the
derived cancellation law `algHom_ext`), adapted to Lean 4.28 / Mathlib v4.28.0
and placed in `VasiuICM.LevelModuli`.  It compiles in this project.  Licence and
provenance: `third_party/fermats-last-theorem`.

Everything else in the table above is rejected **on measured closure size and
toolchain drift**, not on API taste: the smallest donor closure that would
produce an actual finite modular level is 189 modules / 29 394 lines of
Mathlib-4.33 source plus a custom elaborator, and the smallest one that would
give its geometry is 581 modules / 100 204 lines.

## A.4 Consequence for the round

The ported representability core is enough to make Parts B/C/F *formally*
correct in the affine setting — see `RequestProject/Concrete/LevelModuliTower.lean`,
where the finite levels of a represented tower, the level-forgetting transition
morphisms, their functoriality, and the **actual inverse limit**
`Spec (colim_i B₀ i)` with its universal property are constructed and proved.
What the donor could have supplied, and this round does not, is the *input* of
that machinery for the actual modular moduli problem: the packages `M_N`
themselves and their geometry.
