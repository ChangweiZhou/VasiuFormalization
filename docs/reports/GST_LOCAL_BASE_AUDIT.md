# GST / Vasiu local-base audit (new-prompt §3)

Purpose: pin down the *exact* local base ring used in the quadratic-stage /
tame-going-up argument, so that later Lean work uses a **finite henselian local
factor**, not an arbitrary upper-prime localization.

## Primary source passages

* `Vasiu_integral_models_streamlined.tex`, Proposition *Tame going-up criterion*
  (`prop:tame-going-up`), proof (lines ≈ 957–980):

  > "Work at a finite level and **complete at a geometric point of the special
  > fibre**. The target completed local ring is `R = W(k)[[x_1,…,x_d]]`. By
  > purity away from the divisor `(p)`, any ramification of the normalization
  > lies above `(p)`. A composition series of the solvable Galois group reduces
  > the question to a cyclic cover of prime degree `ℓ ≠ p`. Since `R[1/p]`
  > contains the required roots of unity **after a finite unramified extension**,
  > Kummer theory writes the cover as `z^ℓ = u p^a` … ."

* `Vasiu_integral_models_streamlined.tex`, Remark *Why a DVR calculation is
  insufficient* (lines ≈ 982–992): the argument "works over the **full completed
  local ring**" and uses one lift on every geometric component before invoking
  purity — a DVR-only argument fails.

* `GST_8_2_QUADRATIC_STAGE_AUDIT.md`, items 4–5: the local stage is taken "after
  passing to the selected **strictly-henselian / Witt-vector local branch**,
  where the residue extension is [trivial]".

## The local base

The base of the local quadratic/Kummer stage is

```
R = W(k)[[x_1, …, x_d]],   k = \overline{k(v)}  (algebraically closed),
```

i.e. the **completed** local ring at a *geometric* point of the special fibre
(possibly after a finite unramified extension to acquire roots of unity). Hence:

* it is **complete local** (so henselian);
* its residue field `k` is **algebraically closed** (so it is **strictly
  henselian**);
* it is a regular local domain, in fact a formal power series ring over the Witt
  vectors `W(k)` of an algebraically closed field;
* `(p)` is the special-fibre divisor; height-one primes `r ≁ p` are the
  horizontal directions, and their localizations are DVRs.

## The six audit questions

1. **Why does the finite algebra decompose into local factors?**
   Because `R` is henselian local. A module-finite algebra over a henselian local
   ring is a finite product of local rings (idempotent lifting / the
   Hensel structure theorem for finite algebras). This is a *standard external*
   commutative-algebra fact.

2. **Why does the section select one factor?**
   The chosen `W(k)`-valued point (equivalently the section `s : (cover) → V`
   with `V = W(k)`) determines a maximal ideal of the finite algebra, hence a
   unique idempotent, hence one local factor — the "selected factor".

3. **Is the residue field separably closed?**
   Yes; `k = \overline{k(v)}` is algebraically closed, so the base is strictly
   henselian and its residue field is separably closed.

4. **Does a finite étale local factor become isomorphic to the base?**
   Yes. Over a strictly henselian local ring, every finite étale (connected /
   local) algebra is isomorphic to the base (`S ≃ R`), because finite étale
   algebras over a strictly henselian ring are trivial (products of copies of the
   base) — a *standard external* fact.

5. **Is the argument made before or after completion?**
   **After** completion: the proof explicitly says "complete at a geometric point
   of the special fibre" and "works over the full completed local ring". The DVR
   warning confirms a pre-completion / DVR-only argument is insufficient.

6. **Which facts are standard external local algebra (not Vasiu-specific)?**
   * finite algebra over a henselian local ring ⇒ finite product of local rings;
   * finite étale local algebra over a strictly henselian ring ⇒ isomorphic to
     the base;
   * height-one localization of a regular / UFD local ring is a DVR;
   * étaleness descends/ascends along henselization and completion (faithfully
     flat, formally étale base change).
   The Vasiu-specific deductions are: the split/full order-two dichotomy of the
   decomposition group, the order-two generic-fibre construction, the horizontal
   parity from the local Kummer theorem, and the sectioned quadratic
   contradiction.

## Architectural consequence (new-prompt §2)

`Localization.AtPrime 𝔮_{i+1}` (one upper branch) is **not** module-finite over
`R_i = Localization.AtPrime 𝔮_i` in general. The finite object is the
**base-changed algebra**

```
C_{i+1} = R_i ⊗_{A_i} A_{i+1}  =  (A_i \ 𝔮_i)⁻¹ A_{i+1},
```

which after strict henselization / completion of `R_i` decomposes into local
factors permuted transitively by `Q_i`; the section selects one factor. Lean must
build the local stage from this selected finite henselian factor.

### Status in the Lean development (this run)

Verified so far (in `RequestProject/Verified/AdjacentLocalizationInvariant.lean`):
* `AdjacentBaseChange` = `C_{i+1}` as the localization of `A_{i+1}` at the base
  set `𝔮_i.primeCompl`;
* `adjacentBaseChange_moduleFinite` : `Module.Finite R_i C_{i+1}`;
* `adjacent_selectedLocal_isInvariant` : `C_{i+1}^{Q_i} = R_i`
  (the generic `isInvariant_localization`, `(M⁻¹B)^Q = M⁻¹A`);
* `adjacentBaseChangeSection` : the section `s_{i+1}` extends to `C_{i+1} → V`.

Still to do (requires the henselian decomposition, a standard external package):
the split/full factor decomposition of `C_{i+1}` after henselization/completion,
factor selection, the order-two dichotomy, the first-bad-stage argument, and the
local 2-group étaleness conclusion.

---

## §6 (new prompt) — Direct-source audit against `GST_src/ST.tex`

This section audits the completed local base against the **direct** source
`GST_src/ST.tex` (Vasiu), not only the streamlined reconstruction.  Statements
are classified as (1) direct source, (2) standard-commutative-algebra
consequence, or (3) interpretive reconstruction from the streamlined document.

### (1) Direct source statements (`GST_src/ST.tex`)

* **Witt base / perfect residue field.** Line ≈350: "Let `k` be a perfect field
  of characteristic `p`. Let `W(k)` be the ring of Witt vectors…".
* **Complete local ring identification.** Line ≈346: "If `R` is a complete,
  local ring, we identify the categories of `p`-divisible groups over `Spf(R)`
  and `Spec(R)` (cf. [dJ, Lem. 2.4.4])." — the argument is made over the
  *complete* local ring.
* **Algebraically closed residue field and `W(k)[[x_1,…,x_d]]`.** Line ≈376:
  "if `k = \overline{k}`, then there exist isomorphisms
  `Md(D) ≅ Spec(W(k)[[x_1,…,x_{d(r-d)}]])`" (canonical coordinates).  Restated
  as the deformation base at line ≈444: "Let `R := W(k)[[x_1,…,x_{d(r-d)}]]`."
* **Canonical Witt lift.** Lines ≈364, ≈366: the *canonical lift* `D_{W(k)}`
  (resp. `A_{W(k)}`) of an ordinary `p`-divisible group (resp. abelian variety).
* **Finite DVR extensions of `W(k)` and the Tate/Galois picture.** Line ≈372:
  "if `k = \overline{k}`, if `V` is a finite, discrete valuation ring extension
  of `W(k)`, if `K := V[1/p]` … the `p`-adic Galois representation
  `Gal(\overline K / K) → GL(...)` factors through a connected, smooth,
  **solvable** closed subgroup scheme" — the solvable/`2`-group tower input.

### (2) Standard commutative-algebra consequences

* `R = W(k)[[x_1,…,x_d]]` with `k = \overline{k}` is a **complete regular local
  ring**, hence **henselian** with **separably (indeed algebraically) closed
  residue field** `k` — i.e. *strictly henselian* — and a **UFD** (regular ⇒
  UFD), Noetherian domain.  These are exactly the fields recorded in
  `GSTCompletedLocalBaseData` (`Conditional/CompletedLocalBase.lean`).
* The completion map `R_i → R` (from the selected localization to the completed
  geometric local ring) is **faithfully flat** (completion of a Noetherian local
  ring; Stacks 00MC/07NX) — the `faithfullyFlat` field.

### (3) Interpretive reconstruction (streamlined document only)

* The explicit statement that "the finite cover is **normalized after**
  completion and its factor decomposition is that of a finite algebra over the
  completed strictly henselian base" is the reconstruction of
  `Vasiu_integral_models_streamlined.tex` (Prop. *tame going-up*, remark *why a
  DVR is insufficient*).  `ST.tex` supplies the completed base
  `W(k)[[x_1,…,x_d]]`, `k = \overline{k}`, and the solvable Galois tower, but the
  precise before/after-completion normalization ordering is taken from the
  streamlined reconstruction and is **not** attributed verbatim to `ST.tex`.

### Consequence for the Lean development

The factor decomposition must be applied to the **completed base change**
`Ĉ = R ⊗_{R_i} C_{i+1}` over the strictly henselian `R = W(k)[[x_1,…,x_d]]`
(fields recorded in `GSTCompletedLocalBaseData`), **not** to `R_i = (A_i)_{𝔮_i}`,
which need not be henselian.  This resolves review issue 2.

## 2026-07-15 blocker correction

The project is **not** blocked on constructing an actual completed geometric ring before proving the conditional local theorem. The work is separated into:

1. local theorem under arbitrary `GSTCompletedLocalBaseData` (in progress, with invariant base change and factor dichotomy now proved);
2. later geometric adapter producing `GSTCompletedLocalBaseData`.

The current standard-algebra gap is equivariant completed normalization, not the existence of a concrete geometric completed-base instance.
