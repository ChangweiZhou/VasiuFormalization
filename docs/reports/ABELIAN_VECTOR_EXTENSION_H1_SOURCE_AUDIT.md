# M-CRYS 6G — source/API audit for the coherent-`H¹` representation of vector extensions

Scope: what is needed to *construct* a representing object for

```text
V ⟼ Ext(A, V)      (A/S an abelian scheme, V a finite locally free vector group)
```

and what the pinned dependency tree and this repository actually provide.

Pinned environment audited: Lean `v4.28.0`, Mathlib at the revision recorded in
`lake-manifest.json`.  Every "absent" claim below was checked by searching the
pinned Mathlib source tree, not from memory.

---

## 0. Summary table

| # | Item | Verdict |
|---|---|---|
| 1 | existence/construction of `R¹f_*O_A` | **requires genuinely new infrastructure** (no derived pushforward, no enough-injectives for `X.Modules`, no quasi-coherent sheaves in pinned Mathlib) |
| 2 | finite local freeness of `R¹f_*O_A` | **requires a narrowly typed external classical theorem** (cohomology & base change for a proper flat morphism; nothing comparable in Mathlib) |
| 3 | base-change compatibility of `R¹f_*O_A` | **requires a narrowly typed external classical theorem** (same source) |
| 4 | `Ext(A, 𝔾ₐ) ≃ R¹f_*O_A` | **requires a narrowly typed external classical theorem** (Mazur–Messing I §2 / Messing IV; needs item 1 even to state) |
| 5 | extension from `𝔾ₐ` to arbitrary locally free vector groups | **requires new infrastructure** (Zariski descent for the extension groupoid) — *not* formally derivable from the `𝔾ₐ` case with what exists |
| 6 | construction of a universal representing extension from a natural classification | **done in this round, in Lean, with no new hypothesis** (`ExtVecNaturalRepresentationLF.universalExtension`) |
| 7 | later comparison `(R¹f_*O_A)^∨ ≃ ω_{A^∨}` | out of scope for this round (deliberately; needs the dual abelian scheme) |

Two further items, which the brief asks about implicitly, were also audited:

| # | Item | Verdict |
|---|---|---|
| 5′ | module-to-vector-group constructor `M ↦ V(M)` over an affine base | **constructed in this round** (`VasiuICM.moduleVectorGroup`), from relative `Spec` of the actual symmetric algebra |
| 5″ | `V(M)` is an actual *vector group* (so an actual `LocallyFreeVectorGroup`) | **proved in this round for `M` finite free** (`VasiuICM.isVectorGroup_moduleVectorGroup`, `VasiuICM.locallyFreeVectorGroupOfBasis`); open for `M` finitely generated projective, see §3.1 |
| 6′ | from a natural bijection to an *actual* Messing extension | **proved in this round** (Yoneda step, §4 below) |

---

## 1. Mathlib census (pinned revision)

Present, and used:

* `AlgebraicGeometry.Spec`, the `Γ`–`Spec` adjunction
  (`Scheme.toSpecΓ`, `Scheme.ΓSpecIso`, `Scheme.toSpecΓ_naturality`).
* `AlgebraicGeometry.AffineSpace` `𝔸(n; S)` with its functor of points
  (`AffineSpace.homOverEquiv`, `coord`, `hom_ext`).
* `SymmetricAlgebra R M` with its universal property (`SymmetricAlgebra.lift`,
  `algHom_ext`) and the basis comparison
  `SymmetricAlgebra.equivMvPolynomial`.
* Cartesian-monoidal group objects and the representability route to them:
  `CategoryTheory.CommGrpObj.ofRepresentableBy`,
  `GrpObj.ofRepresentableBy`, `yonedaGrp`, `yonedaGrpFullyFaithful`.
* Finiteness/flatness algebra: `Module.FinitePresentation`,
  `Module.FinitePresentation.exists_free_localizedModule_powers`,
  `PrimeSpectrum.freeLocus` and `freeLocus_eq_univ` (finite flat ⇒ locally
  free), `Module.Projective`, `Module.Dual`.
* `AlgebraicGeometry.Scheme.Modules` — the **abelian** category of sheaves of
  modules on a scheme, with the (underived) `pushforward` and `pullback`
  functors.
* Abstract sheaf cohomology on a site: `CategoryTheory.Sheaf.H` (defined as
  `Ext` from the constant sheaf `ℤ`), the Čech complex functor
  `CategoryTheory.SheafCohomology.cechComplexFunctor`, Mayer–Vietoris.

Absent (checked):

* **Quasi-coherent sheaves.**  The string `QuasiCoherent` does not occur
  anywhere in the pinned Mathlib.
* **Relative `Spec`** of a sheaf of algebras.
* **Higher direct images** `Rⁱf_*`: no derived functor of
  `Scheme.Modules.pushforward`, and no `EnoughInjectives` instance for
  `X.Modules` (nor a Grothendieck-abelian instance from which it could be
  obtained), so the derived functor cannot even be formed.
* **Coherence and finiteness theorems**: no proper pushforward preserves
  coherence, no cohomology-and-base-change, no semicontinuity.
* **Ext of group schemes / of sheaves of abelian groups on the fppf site**: the
  abstract `Sheaf.H` machinery exists on a site with `HasSheafify`, but the
  fppf site of a scheme, its abelian sheaves, and the comparison with
  extensions of group schemes are all absent.

Consequence: items 1–4 of the brief cannot be *proved* here, and item 1 cannot
even be *stated* in a source-faithful way without first building either
(a) quasi-coherent sheaves + derived pushforward, or (b) a Čech model for `H¹`
on a chosen affine cover together with its independence of the cover.  Both are
multi-thousand-line developments, and (b) would still leave items 2–4 (which
are the actual mathematical content: coherence, base change, and the
classification of `𝔾ₐ`-extensions) untouched.

Per the brief's own instruction ("choose the smallest architecture sufficient
for this one theorem", "if an external theorem is unavoidable, document its
exact mathematical source and keep its type maximally narrow"), this round does
**not** start a coherent-cohomology framework.  It instead:

1. builds the piece that *is* constructible from the pinned tree — the actual
   vector group `V(M)` of a module, over an affine base;
2. isolates the classical coherent-cohomological output as one narrow interface
   phrased in the project's **actual** extension classifier;
3. proves, with no further hypothesis, the step the brief identifies as
   mandatory (§8 of the brief): from the natural classification to an *actual*
   universal Messing vector extension, and from there to the source-facing
   abelian statement.

---

## 2. Item-by-item audit

### 2.1 Existence/construction of `R¹f_*O_A`

*Status*: requires genuinely new infrastructure.

To define `R¹f_*O_A` one needs a category of `O_A`-modules (present), an exact
pushforward-with-derived-functor (absent: no injectives), or a Čech model
(possible in principle: `cechComplexFunctor` exists, but the comparison of Čech
`H¹` with derived `H¹`, and the independence of the cover, are absent).

Nothing in the project depends on this object being *constructed*: the
interface of §3 below asks only for the finite locally free module `M` and the
classification it induces, which is exactly how Mazur–Messing use it.

### 2.2 Finite local freeness of `R¹f_*O_A`

*Status*: narrowly typed external classical theorem.

Source: Mumford, *Abelian Varieties*, §5 (cohomology and base change) /
EGA III 7.8; for abelian schemes, `f_*O_A = O_S` and `R¹f_*O_A` is locally free
of rank `g`.  Mathlib has no cohomology-and-base-change theorem of any kind.

In this repository the hypothesis appears only as: "`M` is a finitely generated
projective `R`-module" (equivalently, finite locally free over the affine base),
supplied to the interface.  It is *not* stated as an axiom.

### 2.3 Base-change compatibility

*Status*: narrowly typed external classical theorem, same source.

Not used by the present chain: the interface is formulated relatively over the
actual base `Spec R` and never passes to fibres, so no base-change statement is
required downstream of it.  (This is the brief's §4 requirement: the
construction is relative, and nothing in it is fibrewise.)

### 2.4 `Ext_{grp.sch/S}(A, 𝔾ₐ) ≃ R¹f_*O_A`

*Status*: narrowly typed external classical theorem
(Mazur–Messing, LNM 370, I §2; Messing, LNM 264, IV).

Note carefully what `Ext` means here: the repository's classifier is
`Va3.Dieudonne.Messing.ExtVecClassLF A V`, the quotient of **actual**
`MessingVectorExtension`s of `A` with kernel identified with `V` by **actual**
isomorphism of extensions.  The interface introduced in this round
(`ExtVecNaturalRepresentationLF`) is phrased with that classifier and with no
other extension-class type; the brief's prohibition on introducing an unrelated
abstract `ExtensionClass` is respected.

### 2.5 From `𝔾ₐ` to arbitrary locally free vector groups

*Status*: requires new infrastructure (not attempted this round).

Additivity of `Ext(A, −)` in the vector group would give the finite free case
`V(O_S^n)`; the locally free case needs Zariski (or fppf) descent for the
groupoid of extensions, which the project does not have (it has fppf descent for
*morphisms*, not for extension objects).  Accordingly the interface of §3 asks
for the classification for *all* finite locally free `V` at once, exactly as
Mazur–Messing state it, rather than for `𝔾ₐ` alone plus an unproved reduction.
This is deliberate: assuming the `𝔾ₐ` case and *asserting* the general case
would be a strictly stronger and less honest hypothesis than assuming the
statement actually proved in the source.

### 2.6 Construction of a universal representing extension

*Status*: **proved in this round, no hypothesis added.**

See §4.

### 2.7 Comparison with `ω_{A^∨}`

*Status*: deliberately out of scope (brief §11).  No `Pic⁰`, Picard scheme,
Poincaré bundle, dual abelian scheme or biextension is constructed or used, and
the hostile audit of §2.4 shows that none is needed for the representability
statement itself: Mazur–Messing's representing object is
`(R¹f_*O_A)^∨`, and the identification with `ω_{A^∨}` is a separate theorem
used nowhere in the chain closed here.

---

## 3. What was built in Lean this round

### 3.1 `RequestProject/Crystalline/ModuleVectorGroup.lean` — the vector group `V(M)`

For `R : CommRingCat` and an arbitrary `R`-module `M`:

* `VasiuICM.ModuleVectorGroup.vgOver R M` — the actual `Spec R`-scheme
  `Spec (Sym_R M)` (relative `Spec` of the actual symmetric algebra; no opaque
  carrier);
* `ptsSubgroup R M Y` — the actual group of `R`-linear maps `M → Γ(Y, O_Y)`;
* `ptsEquiv` / `vgRepresentableBy` — the **proved** functor-of-points identity
  `Hom_{Spec R}(Y, V(M)) ≃ Hom_R(M, Γ(Y, O_Y))`;
* `vgCommGrpObj` — the resulting actual commutative group-object structure;
* `VasiuICM.moduleVectorGroup R M : CommGroupSchemeOver (Spec R)` — the actual
  commutative group scheme;
* `toPts_mul` — the group law **is** the addition of points.

This is the module-to-vector-group constructor the brief's §5 asks for, over an
affine base.  It needs no finiteness or projectivity hypothesis.

### 3.1a `RequestProject/Crystalline/ModuleVectorGroupFree.lean` — `V(M)` is a vector group

For a module `M` with an actual **finite basis** `b : Module.Basis n R M`:

* `freePt` / `freePt_coords` / `freePt_basis` — the proved coordinatewise
  description of the functor of points: a point of `V(M)` over `Y` is exactly an
  `n`-tuple of global sections of `Y`;
* `basisHom`, `basisInv` — the two actual comparison morphisms between
  `𝔸(n; Spec R)` and `V(M)`, proved mutually inverse;
* `isMonHom_basisHom` — the comparison is an actual homomorphism of group
  objects (its `one`/`mul` compatibilities are proved on points);
* `ModuleVectorGroup.affineSpaceGroupIso` — the resulting actual
  `GroupSchemeIsoOver (𝔸(n; Spec R)) (V(M))`;
* `VasiuICM.isVectorGroup_moduleVectorGroup` — hence `V(M)` is an actual vector
  group in the project's intrinsic sense `IsVectorGroup`;
* `VasiuICM.locallyFreeVectorGroupOfBasis` — hence an actual object of the
  project's class `LocallyFreeVectorGroup (Spec R)`.

This closes item 5″ of the table for finite free modules: the representing
object can now be *constructed from a module* rather than assumed.

Still open (recorded honestly): that `moduleVectorGroup R M` is
`IsVectorGroupLocally` when `M` is only finitely generated projective.  The
algebra input exists in Mathlib
(`Module.FinitePresentation.exists_free_localizedModule_powers`,
`freeLocus_eq_univ`) and the geometric comparison `V(R^n) ≅ 𝔸(n; Spec R)` is now
proved; what is still missing is the base-change identity
`V(M) ×_{Spec R} Spec R_f ≅ V(M_f)` together with the assembly of the basic-open
cover.  Until that is proved, the datum of §3.3 uses a finite free module, and
the datum of §3.2 takes `K` as an actual object of the project's actual class
`LocallyFreeVectorGroup`.

### 3.2 `RequestProject/Crystalline/AbelianExtVecH1Representation.lean` — the interface and the Yoneda step

* `ExtVecNaturalRepresentationLF A H K` — the narrow classical interface: a
  family of bijections `Hom(K, V) ≃ ExtVecClassLF A V`, natural in the finite
  locally free vector group `V` with respect to composition and pushout.  This
  is precisely the output of Mazur–Messing I §2 (with `K = V((R¹f_*O_A)^∨)`),
  expressed with the project's actual classifier.
* `RelativeH1ExtVecDatum A` — the same datum packaged with the round-6E pushout
  structure.

### 3.3 `RequestProject/Crystalline/AbelianExtVecH1FreeModule.lean` — the constructed representing object

* `RelativeH1FreeModuleDatum A` — the classification datum in which the
  representing object is **not** an abstract input: it consists of an actual
  finite free `R`-module `N` (classically `N = (R¹f_*O_A)^∨`) together with the
  natural classification `Hom(V(N), −) ≃ Ext(A, −)` for the *constructed* vector
  group `V(N) = Spec Sym_R(N)`.
* `RelativeH1FreeModuleDatum.universalExtension` — the actual extension of `A`
  by that actual group scheme.
* `abelianSchemeUniversalVectorExtensionExists_of_h1FreeModule` — the
  source-facing abelian statement obtained from it and the round-6F input.

The realized chain is therefore

```text
finite free module N → K = V(N) = Spec Sym_R(N) → actual representing extension U
  → ExtVecRepresentationLocallyFree U → 6E + 6F → universal Messing vector extension
  → AbelianSchemeUniversalVectorExtensionExists A.
```

---

## 4. The Yoneda step (brief §8), proved

```text
Θ : Hom(K, −) ≃ Ext(A, −)  natural
    ⟹ U := an actual representative of Θ_K(id_K)   -- an actual VectorExtensionByGroup A K
    ⟹ ∀ V φ, Θ_V(φ) = φ_*[U]                       -- classify_eq
    ⟹ ExtVecRepresentationLocallyFree H U           -- the round-6D/6F notion
```

so the output is an **actual** extension, not merely the existence of a class,
and its classifying map is exactly the given bijection.  Combined with rounds 6E
and 6F:

```text
ContractedProductQuotients A            (6E, geometric input)
+ natural H¹ classification with kernel K (this round's interface)
+ Hom(A, V) = 0                          (6F, geometric input)
⟹ AbelianSchemeUniversalVectorExtensionExists A
```

(`abelianSchemeUniversalVectorExtensionExists_of_h1Classification`).  The
hypotheses contain no global-freeness bridge, no dual abelian scheme, no
`Hom`-into-Witt candidate, no `ω_{A^∨}`, no arbitrary extension-class type and
no universal-extension hypothesis.

---

## 5. Remaining boundary after this round

1. `ContractedProductQuotients A` — round-6E geometric input (fppf quotients of
   the prequotient by the antidiagonal action).
2. `AbelianToLocallyFreeVectorGroupHomZero A` — round-6F geometric input
   (`Hom(A, V) = 0`).
3. The relative-`H¹` classification datum of §3.2/§3.3 — items 1, 2, 4, 5 of the
   table in §0, i.e. the classical coherent-cohomological theorem of
   Mazur–Messing.
4. (Technical, not on the critical path of the statement) the locally free case
   of item 5″: `V(M)` for `M` finitely generated projective, see §3.1a.

Nothing else stands between an abelian scheme and its universal vector
extension in this repository.
