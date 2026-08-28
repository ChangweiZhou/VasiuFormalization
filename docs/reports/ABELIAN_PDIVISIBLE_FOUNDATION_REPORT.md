# M-CRYS 1 — Abelian schemes, group schemes and the `p`-divisible torsion tower

Round: **M-CRYS 1**, first round of the crystalline/deformation program.
Date: 16 August 2026.

This round builds the missing *geometric* layer under Vasiu's formal-smoothness
engine: actual group schemes over a base scheme, actual multiplication by `n`,
actual torsion schemes, an actual abelian-scheme carrier and the actual
`p`-divisible torsion tower.  **No crystalline theory is started here** — no
Witt crystals, no Dieudonné modules, no Grothendieck–Messing, no crystalline
cohomology, no filtered `F`-crystals.  The existence of the `p`-divisible
carrier below does *not* mean crystalline theory has begun; it means the
objects those theories will consume now exist.

New modules (all built individually, all `sorry`-free, no new axioms):

```
RequestProject/Crystalline/GroupSchemeOver.lean
RequestProject/Crystalline/MultiplicationByN.lean
RequestProject/Crystalline/KernelGroupObject.lean
RequestProject/Crystalline/TorsionScheme.lean
RequestProject/Crystalline/AbelianSchemeCore.lean
RequestProject/Crystalline/PDivisibleTower.lean
RequestProject/Crystalline/PDivisibleGroup.lean
RequestProject/Crystalline/Examples.lean
RequestProject/Audit/CrystallineFoundationGuards.lean
```

No file outside `RequestProject/Crystalline/` and
`RequestProject/Audit/CrystallineFoundationGuards.lean` was touched; in
particular `RequestProject/MinimalCore.lean`, `ARISTOTLE_SUMMARY.md`,
`Va3_src/**`, `GST_src/**`, and all `AE3*`, `GeneralLinear*`, `Shimura*`,
`HodgeCover*` files are untouched.

---

## 1. Primary-source dependency audit (Va3 §5)

Line numbers refer to `Va3_src/Va3_2003.tex`.

| Va3 place | what is consumed |
| --- | --- |
| §5.1.2, Step 1 (l. 3305–3325) | the universal principally polarized **abelian scheme** `(𝒜, 𝒫_𝒜)` over `Sh_p(GSp(W,ψ), S)`, its pull-backs `(𝒜_ℳ, 𝒫_ℳ)`, `(𝒜_𝒩, 𝒫_𝒩)`, and the abelian scheme `(A, p_A)` over `V` obtained from a point `m_V : Spec V → 𝒩̄` |
| §5.1.2 / §5.3.4' (l. 4304) | level-`N` structures given as isomorphisms `(L ⊗ ℤ/Nℤ, ψ) ≅ (A[N], p_A)` of **principally quasi-polarized finite flat group schemes** over `W(k)` — i.e. the **`N`-torsion scheme** `A[N]` and its **finite flatness** |
| §5.2.2 (l. 3469–3475) | the Frobenius crystal given by the dual of the Lie algebra of the universal vector extension **of the abelian scheme `A`, equivalently of the `p`-divisible group of `A`** |
| §5.2.2.1 (l. 3491) | the contravariant **Dieudonné module** of `A_F` |
| §5.2 (l. 3712) | crystalline cohomology of the abelian scheme; comparison with `H¹_dR(A/W(k))` (l. 4318) |
| §5.3 (l. 3840–3960) | existence of a good **lift over `W(k)`** of the abelian scheme, together with its filtered `F`-crystal |
| §5.4, Step 4 (l. 4044–4140) | deformation: Grothendieck–Messing ([Me], l. 4079) and [Fa3, Th. 10] (l. 4132) produce **abelian schemes over `R̄₀`** deforming `A₀`, with their principal polarizations |

Dependency graph (what each layer *needs* from the layer below):

```
formal smoothness  (Va3 §5.4)
    ↑ needs
Grothendieck–Messing deformation of A / of its p-divisible group
    ↑ needs
Dieudonné / crystalline realisation of the p-divisible group of A
    ↑ needs
p-divisible group of A  =  tower  A[p] → A[p²] → A[p³] → ⋯
    ↑ needs
torsion schemes A[p^n]  =  ker([p^n] : A → A),  finite locally free over the base
    ↑ needs
multiplication by n on a commutative group scheme
    ↑ needs
abelian scheme A/S  =  smooth proper commutative group scheme with connected
                       geometric fibres
    ↑ needs
group / commutative group scheme over a base scheme, actual fibre products
```

Structure required *later* on an abelian scheme and its `p`-divisible group,
and therefore built (or explicitly isolated) now:

1. an actual group law over the base, so that `[n]` and kernels exist;
2. actual `[p^n]` and actual kernels `A[p^n]`, with actual transition
   morphisms — this is exactly what the Dieudonné functor is applied to;
3. finite local freeness of `A[p^n]` over the base (needed to have a
   Barsotti–Tate group at all, and to have a Dieudonné crystal of the right
   rank);
4. smoothness and properness of `A → S` (needed for base change of the de Rham
   / crystalline cohomology, and for the deformation theory);
5. base change compatibility of everything, since §5.3–§5.4 constantly pull
   back along `Spec W(k) → 𝒩`, `Spec R̄₀ → …`.

Dieudonné theory itself is deliberately **not** formalized in this round.

---

## 2. ACTUAL — what is constructed and proved here

Everything in this section is an actual construction or an actual proved
theorem in the project; nothing is a free predicate or a `Points`-style
stand-in.

### Group schemes over a base (`GroupSchemeOver.lean`)

* `VasiuICM.GroupSchemeOver S`: carrier scheme, structure morphism
  `carrier ⟶ S`, multiplication on the **actual** fibre product
  `sqOver hom = Limits.pullback hom hom`, identity section `S ⟶ carrier`,
  inversion, and the group axioms as **actual equalities of scheme
  morphisms** (`one_mul`, `mul_one`, `mul_assoc` on the actual triple fibre
  product, `inv_mul_cancel`, `mul_inv_cancel`), together with compatibility
  over `S` (`mul_hom`, `one_hom`, `inv_hom`).
* Two-way bridge with Mathlib's group objects: `GroupSchemeOver.grpObj`
  (`GrpObj (Over.mk hom)` for the cartesian monoidal structure of `Over S`,
  which *is* the fibre product) and `GroupSchemeOver.ofOver`.  The group object
  therefore exists in the category of `S`-schemes.
* `VasiuICM.CommGroupSchemeOver S`: commutativity as the actual equality
  `(pullbackSymmetry hom hom).hom ≫ mul = mul`; `isCommMonObj`, `ofOverComm`.
* Actual constructions: `trivial S`, `prod G H` (carrier = actual fibre
  product), `baseChange G g` (carrier = actual fibre product).

### Multiplication by `n` (`MultiplicationByN.lean`)

* `mulByN G n : G.carrier ⟶ G.carrier`, an actual scheme morphism.
* Proved: `mulByN_comp_hom` (`[n]` is over `S`), `mulByN_zero`
  (`[0] = e ∘ π`), `mulByN_one`, `mulByN_add` (`[m+n]` is the product of `[m]`
  and `[n]` through the actual fibre product), `mulByN_mul`
  (`[m·n] = [m] ≫ [n]`), and `mulByN_baseChange` (compatibility with base
  change).

### Kernels of homomorphisms of group objects (`KernelGroupObject.lean`)

* `kerSubgroup`, `kerFunctor`: the kernel presheaf of groups, built from the
  actual hom-groups.
* `grpObjOfKernelRepresentableBy`, `isCommMonObj_of_kernel_representableBy`:
  a representing object of the kernel presheaf is an actual (commutative)
  group object.
* `isMonHom_pow`: powers of homomorphisms of commutative monoid objects are
  homomorphisms — this is what makes `[n]` a homomorphism.

### Torsion schemes (`TorsionScheme.lean`)

* `torsionCarrier G n = Limits.pullback (mulByN G n) G.one`: the actual
  `n`-torsion scheme `G[n]`, i.e. the actual kernel of `[n]`, as a fibre
  product of `[n] : G ⟶ G` with the identity section over the base.
* `torsionIncl`, `torsionStruct`: the actual morphisms `G[n] ⟶ G`, `G[n] ⟶ S`,
  with `torsionIncl_comp_mulByN` and `torsionIncl_comp_hom`.
* `torsionRepresentableBy`: `G[n]` actually represents the kernel of `[n]` on
  the functor of points of `G` in `Over S`; hence `torsionGrpObj`,
  `torsionIsCommMonObj` and `torsion G n : CommGroupSchemeOver S` — the actual
  induced commutative group-scheme structure.
* `isClosedImmersion_one` and `isClosedImmersion_torsionIncl`: for separated
  structure morphism, `G[n] ⟶ G` is an actual `IsClosedImmersion`.
* `torsionBaseChange` with `torsionBaseChange_comp_incl`,
  `torsionBaseChange_comp_struct`: actual functoriality in the base.

No `TorsionSubgroup : Type` and no `IsNTorsion : Prop` occurs anywhere.

### Abelian-scheme core (`AbelianSchemeCore.lean`)

* `AbelianSchemeCore S` extends `CommGroupSchemeOver S` with the **actual
  Mathlib morphism classes** `AlgebraicGeometry.Smooth hom` and
  `AlgebraicGeometry.IsProper hom`, plus geometric connectedness of the fibres.
  Local finite presentation and separatedness are then actual Mathlib
  consequences (`Smooth → LocallyOfFinitePresentation`,
  `IsProper → IsSeparated`) rather than extra fields.
* `AbelianSchemeCore.torsion` and `isClosedImmersion_torsionIncl`: the actual
  `A[n]` and the actual closed immersion `A[n] ⟶ A`.

### `p`-divisible torsion tower (`PDivisibleTower.lean`)

* `one_comp_mulByN`: `[n]` kills the identity section.
* `torsionMap (h : m ∣ m') : G[m] ⟶ G[m']`, an actual morphism, an actual
  **closed immersion** when the structure morphism is separated
  (`isClosedImmersion_torsionMap`); `torsionMulBy k : G[m·k] ⟶ G[m]`, the
  actual morphism induced by multiplication by `k`.
* `TorsionTowerData S`: stages, actual transition morphisms, over the base, all
  closed immersions.
* `AbelianSchemeCore.torsionStage p n = A[p^n]`, `torsionTransition`,
  `torsionMulByP`, and
  `AbelianSchemeCore.pDivisibleTorsionTower : TorsionTowerData S` — the actual
  tower `A[p] → A[p²] → A[p³] → ⋯` whose stages are **definitions** from
  `A[p^n]`, never supplied schemes; with the proved compatibilities
  `torsionTransition_comp_incl`, `torsionMulByP_comp_incl`,
  `torsionMulByP_comp_hom`.

### Abstract `p`-divisible carrier (`PDivisibleGroup.lean`)

* `PDivisibleGroup S p`: stages are actual commutative group schemes with
  actual finite-locally-free structure morphisms, transitions are actual closed
  immersions, `p^n` actually kills `G_n`, and exactness is expressed by
  **actual isomorphisms of actual schemes** `G_n ≅ G_{n+1}[p^n]` onto the
  actually constructed torsion schemes, compatible with the transitions.  No
  stage is an arbitrary `Type`.
* `PDivisibleGroup.toTorsionTowerData`, and the non-vacuity witness
  `PDivisibleGroup.trivial`.

### Examples / non-vacuity (`Examples.lean`)

* trivial commutative group scheme, its product and its base change;
* `[k]` computed on the trivial group scheme (`trivial_mulByN`);
* `(trivial S)[k]` actually isomorphic to `S` (`trivialTorsionIso`), with
  `IsIso` structure morphism, hence actually finite locally free;
* `trivialAbelianScheme S : AbelianSchemeCore S` — a genuine inhabitant of the
  abelian-scheme carrier, with smoothness, properness and geometric
  connectedness of the fibres actually verified (the fibres are spectra of
  algebraically closed fields);
* `trivialAbelianScheme_torsionFiniteFlat`: the §7 boundary statement is
  **proved** for this abelian scheme, so it is not vacuous;
* the actual torsion tower and the actual trivial `p`-divisible group.

An elliptic curve was deliberately *not* attempted as an abelian scheme.

---

## 3. EXTERNAL — what is isolated and not proved

| Item | Where | Status |
| --- | --- | --- |
| **Geometric connectedness of fibres** | `HasGeometricallyConnectedFibres` in `AbelianSchemeCore.lean` | Mathlib (as pinned) has **no** predicate for geometrically connected fibres of a morphism of schemes. Isolated as one predicate, indexed by the *actual* structure morphism and stated with the *actual* fibre product `X ×_S Spec K` for algebraically closed `K`. |
| **Finite local freeness of `A[p^n]`** | `IsFiniteLocallyFreeMorphism`, `AbelianSchemeTorsionFiniteFlatTheorem` in `AbelianSchemeCore.lean` | Mathlib has no `IsFiniteLocallyFree` morphism class and no theorem that `A[n]` is finite flat for an abelian scheme. The statement boundary is isolated as a `Prop`-valued definition **about the actually constructed scheme** `A[p^n] ⟶ S`, phrased with the actual classes `IsFinite`, `Flat`, `LocallyOfFinitePresentation`. It is never assumed as an axiom: it is carried as an explicit hypothesis where needed, and it is *proved* for the trivial abelian scheme. |
| **Rank `p^{2gn}` of `A[p^n]`** | — | Deferred, as permitted: relative-dimension infrastructure for abelian schemes does not exist yet. Finite local freeness is kept without the rank. |
| **Barsotti–Tate exactness as an fppf quotient** | `PDivisibleGroup.torsionIso`, `torsionIso_comp_incl` | The fppf-sheaf quotient theory (`G_{n+1}/G_n`) is not available. Instead of faking it, exactness is imposed in the equivalent "`G_n` is the `p^n`-torsion of `G_{n+1}`" form, using actual isomorphisms of the actually constructed torsion schemes. |
| **Hopf-algebra ⇄ affine group scheme adapter** | not built | Mathlib has no `HopfAlgebra`-to-`Spec` group-object bridge (no occurrence of `HopfAlgebra` in `Mathlib/AlgebraicGeometry` or `Mathlib/CategoryTheory`). Bridging the project's `AffineGroupHopf R` to a `GroupSchemeOver (Spec R)` requires transporting all Hopf axioms across `AlgebraicGeometry.pullbackSpecIso`, which is not cheap; it was therefore skipped, as the round's instructions allow. Codex's affine-group library was not refactored or touched. |

---

## 4. Exact dependency list for M-CRYS 2

M-CRYS 2 (Dieudonné / crystalline realisation) can rely on the following, all
of which now exist and are `sorry`-free:

1. `VasiuICM.CommGroupSchemeOver S` — commutative group scheme, with
   `trivial`, `prod`, `baseChange`.
2. `VasiuICM.CommGroupSchemeOver.mulByN` and its laws
   (`mulByN_zero/one/add/mul/baseChange`).
3. `VasiuICM.CommGroupSchemeOver.torsion` — the actual `G[n]`, with
   `torsionIncl` (closed immersion in the separated case), `torsionStruct`,
   and `torsionBaseChange`.
4. `VasiuICM.AbelianSchemeCore S` — smooth, proper, geometrically connected
   fibres; `AbelianSchemeCore.torsion`.
5. `VasiuICM.AbelianSchemeCore.pDivisibleTorsionTower` — the actual tower
   `A[p^n]` with actual transitions and `[p]`-compatibility, plus
   `VasiuICM.TorsionTowerData`.
6. `VasiuICM.PDivisibleGroup S p` — the abstract Barsotti–Tate carrier.
7. `VasiuICM.IsFiniteLocallyFreeMorphism`, and the isolated boundary
   `VasiuICM.AbelianSchemeTorsionFiniteFlatTheorem` (to be passed as a
   hypothesis, never as an axiom).
8. `VasiuICM.HasGeometricallyConnectedFibres` (isolated predicate).
9. Regression protection: `RequestProject/Audit/CrystallineFoundationGuards.lean`
   (checks the carriers exist, are built from actual fibre products and actual
   Mathlib morphism classes, and depend on no nonstandard axiom).

Inputs M-CRYS 2 will have to supply itself (not present anywhere yet):

* Witt vectors as a base for these carriers (`W(k)`-schemes as `Scheme`);
* the Dieudonné functor on finite locally free commutative group schemes over
  a base of characteristic `p`, i.e. the actual assignment
  `G ↦ D(G)` applied to the stages of `pDivisibleTorsionTower`;
* crystals over the crystalline site (or the `MF`-category formulation used in
  Va3 §5.2), and the universal vector extension of an abelian scheme;
* the comparison `H¹_dR(A/W(k)) = H¹_crys(A_k/W(k))` used at Va3 l. 4318;
* Grothendieck–Messing deformation, which consumes the tower and produces
  lifts of `A` — Va3 §5.4.

Nothing in this round pretends to have started any of those.

---

## 5. Final checkpoint status (16 August 2026)

Focused re-verification of the round, module by module:

```
lake build RequestProject.Crystalline.GroupSchemeOver        ✔
lake build RequestProject.Crystalline.MultiplicationByN      ✔
lake build RequestProject.Crystalline.KernelGroupObject      ✔
lake build RequestProject.Crystalline.TorsionScheme          ✔
lake build RequestProject.Crystalline.AbelianSchemeCore      ✔
lake build RequestProject.Crystalline.PDivisibleTower        ✔
lake build RequestProject.Crystalline.PDivisibleGroup        ✔
lake build RequestProject.Crystalline.Examples               ✔
lake build RequestProject.Audit.CrystallineFoundationGuards  ✔
```

`RequestProject/Audit/CrystallineFoundationGuards.lean` elaborates, hence all of
its checks pass: every load-bearing carrier of the list in §2 exists, the
constructions really unfold to `CategoryTheory.Limits.pullback` and to Mathlib's
actual group-object and morphism classes, and **no** listed declaration depends
on any axiom outside `propext`, `Classical.choice`, `Quot.sound` (in particular
none depends on `sorryAx`).

A focused scan of `RequestProject/Crystalline/**` and of the guard module finds
no `sorry`, no `admit`, no `axiom` declaration, no `unsafe`, no
`@[implemented_by]` and no `native_decide`.  No temporary
`RequestProject/Crystalline/Scratch.lean` exists, and no module of this round
imports anything from `RequestProject.Scratch`.

### The one statement that must not be over-read

> **An arbitrary `AbelianSchemeCore` does *not* yet canonically produce an
> actual `PDivisibleGroup`.**

What exists for an arbitrary `A : AbelianSchemeCore S` is the actual tower
`A.pDivisibleTorsionTower : TorsionTowerData S`, i.e. the actual schemes
`A[p^n]` with actual closed-immersion transitions over `S`.  To upgrade that
tower to a term of `PDivisibleGroup S p` two mathematical inputs are still
missing, and neither is proved here:

1. `VasiuICM.AbelianSchemeTorsionFiniteFlatTheorem` — general finite local
   freeness of `A[p^n] ⟶ S`.  Proved here **only** for
   `Examples.trivialAbelianScheme`; that example does not make the general
   statement true, and the general statement is not assumed anywhere.
2. the Barsotti–Tate exactness input, in the torsion form used by the carrier:
   the isomorphisms `A[p^n] ≅ A[p^{n+1}][p^n]` compatible with the transitions
   (`PDivisibleGroup.torsionIso`, `torsionIso_comp_incl`).

Kept separate from those two, `VasiuICM.HasGeometricallyConnectedFibres` remains
the one part of the abelian-scheme definition with no Mathlib counterpart; it is
an isolated predicate on the actual structure morphism, not a proved theorem.

### Round status

* Scheme 9 (the abstract `p`-divisible carrier and its inhabitant): complete.
* **M-CRYS 1 = COMPLETE AS FOUNDATION.**  The geometric layer (group schemes,
  `[n]`, torsion schemes, abelian-scheme core, the `A[p^n]` tower, the abstract
  `p`-divisible carrier, and the trivial examples) is built and verified; the
  abelian → `p`-divisible bridge is deliberately left open behind the two
  external inputs above.
* No Witt vectors, no Dieudonné theory, no crystalline cohomology and no
  Grothendieck–Messing theory has been started.
