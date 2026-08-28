# AE.3 quotient-base infrastructure (Prompt 1 of the post-correction round)

Date: 2026-08-10.
New module: `RequestProject/Conditional/AE3QuotientBase.lean` (builds clean,
no `sorry`, no new axiom).
New regression guard: end of `RequestProject/Audit/GateTests.lean`.

This round builds **only the base rings** of Vasiu §4.3.6(3) out of the chart
ideals `I_i ⊂ R`.  No affine group, no coordinate algebra and no descent datum
was migrated; those are Prompts 2–4.

```text
component base i      = R / I_i
pairwise overlap      = R / (I_i + I_j)
triple overlap        = R / (I_i + I_j + I_k)      (formalization construction)
```

---

## 1. Audit of `VasiuAE3ActualSourceData.quotientIdeal`

**Finding.**  Before this round the field was exactly

```lean
quotientIdeal : Index → Ideal R
```

with **no source hypotheses attached**, and — apart from its own docstring — it
was **consumed nowhere** in the package: `rg` over the project found only the
declaration site, the trivial model `TrivialAE3Model` (which sets every ideal to
`⊥`), and a prose mention in the source-type census.  So the family of chart
ideals existed as data but played no role in any base ring, group or algebra.
That is precisely the defect recorded in
`AE3_COMPONENT_OVERLAP_BASE_SOURCE_CORRECTION.md`.

Vasiu's source additionally requires

```text
each I_i is an intersection of codimension-zero primes;
⋂_i I_i = 0.
```

**Both conditions are now available concretely — no faked interface was
introduced.**

* A codimension-zero prime is a height-zero prime, i.e. a minimal prime, and
  Mathlib supplies that set as `minimalPrimes R`.  Hence

  ```lean
  def IsCodimensionZeroComponentIdeal (I : Ideal R) : Prop :=
    ∃ S : Set (Ideal R), S ⊆ minimalPrimes R ∧ I = sInf S
  ```

  is a literal transcription, not an opaque `Prop`-valued interface.  Nothing
  external is invoked, and the predicate is refutable for concrete ideals.

* `⋂_i I_i = 0` is represented concretely as `⨅ i, ideal i = ⊥`.

Both are packaged in

```lean
structure ComponentIdealFamily (R) (Index) where
  ideal                            : Index → Ideal R
  ideal_isCodimensionZeroComponent : ∀ i, IsCodimensionZeroComponentIdeal (ideal i)
  iInf_ideal_eq_bot                : ⨅ i, ideal i = ⊥
```

whose fields are ordinary hypotheses about the independently given family
`ideal` (no caller-selected proposition, so Gate G3 is not engaged).
`ComponentIdealFamily.bot` records that the structure is not vacuous.

**No external Target-O interface was needed for this item**, and none was
added: the scope rule of the prompt ("do not fake the codimension-zero-prime
condition") is satisfied by a concrete definition rather than by a narrowly
named `Prop`.

### 1.1 Audit consequence: the condition collapses over an integral base

`VasiuAE3ActualSourceData` carries `IsDomain R` (it is the noetherian *integral*
base of the schematic-closure layer).  Over a domain the only minimal prime is
`⊥`, so:

```lean
theorem IsCodimensionZeroComponentIdeal.eq_bot_or_eq_top
    [IsDomain R] (hI : IsCodimensionZeroComponentIdeal I) : I = ⊥ ∨ I = ⊤
```

Therefore every chart ideal of an integral base is `⊥` or `⊤`, and every
component base is `R` itself or the zero ring — exactly the collapse this round
exists to prevent.

**Decision.**  The two source conditions are therefore **not** attached to
`VasiuAE3ActualSourceData.quotientIdeal` in this round.  Attaching them would
force the wrong-base collapse back into the package by a different route, and
the honest reading is that Vasiu's ring at §4.3.6(3) — whose components are the
`I_i` — is not the integral base of the schematic-closure layer.  Reconciling
the two bases is a genuine source question and is listed as an open item for
the later rounds; it is *not* silently resolved here.  This is a status record,
not a proved claim about Vasiu's text.

---

## 2. Component bases

```lean
abbrev componentBase (I : Index → Ideal R) (i : Index) : Type u := R ⧸ I i
def   componentQuotient      : R →+* componentBase I i
def   componentQuotientAlgHom : R →ₐ[R] componentBase I i
theorem componentQuotient_surjective
theorem componentQuotient_eq_zero_iff
```

`componentBase` is an `abbrev`, so the only instances in force are the
canonical Mathlib quotient instances (`CommRing`, `Algebra R` via
`Ideal.Quotient.algebra`).  No instance is installed by hand.  The strongest
algebra map Mathlib supports here is the `R`-algebra map
`Ideal.Quotient.mkₐ`, which is what `componentQuotientAlgHom` is.

Package-level wrapper: `VasiuAE3ActualSourceData.ComponentBase D i`.

---

## 3. Pairwise overlap ideals and bases

```lean
def   overlapIdeal I i j := I i ⊔ I j        -- the ideal sum I_i + I_j
abbrev overlapBase  I i j := R ⧸ overlapIdeal I i j
theorem overlapIdeal_comm : overlapIdeal I i j = overlapIdeal I j i
theorem overlapIdeal_idem : overlapIdeal I i i = I i
def componentToOverlapLeft  : componentBase I i →ₐ[R] overlapBase I i j
def componentToOverlapRight : componentBase I j →ₐ[R] overlapBase I i j
```

Both restriction maps are **constructed** from `I_i ≤ I_i + I_j` and
`I_j ≤ I_i + I_j` by the universal property of the quotient
(`Ideal.Quotient.factorₐ`); neither is postulated.  Their compatibility with the
quotient maps out of `R` is proved
(`componentToOverlapLeft_comp_componentQuotient` and its right analogue), and
`componentToOverlapLeft_surjective` is proved.

Package-level wrappers: `overlapIdeal`, `OverlapBase`, `componentToOverlapLeft`,
`componentToOverlapRight`.

---

## 4. Canonical symmetry of overlap bases

```lean
def overlapBaseComm : overlapBase I i j ≃ₐ[R] overlapBase I j i
```

an **`AlgEquiv` over `R`**, obtained from `overlapIdeal_comm` through
`Ideal.quotientEquivAlgOfEq`; the quotient algebra structures do permit the
algebra form, so the weaker `RingEquiv` was not used.  Proved:
`overlapBaseComm_mk`, `overlapBaseComm_symm_apply` (involutivity) and
`overlapBaseComm_comp_componentToOverlapLeft` (the symmetry exchanges the two
canonical restrictions).

---

## 5. Triple overlap

```lean
def   tripleOverlapIdeal I i j k := I i ⊔ I j ⊔ I k
abbrev tripleOverlapBase  I i j k := R ⧸ tripleOverlapIdeal I i j k
def componentToTriple      : componentBase I i →ₐ[R] tripleOverlapBase I i j k
def overlapToTripleLeft    : overlapBase I i j →ₐ[R] tripleOverlapBase I i j k
def overlapToTripleMiddle  : overlapBase I i k →ₐ[R] tripleOverlapBase I i j k
def overlapToTripleRight   : overlapBase I j k →ₐ[R] tripleOverlapBase I i j k
```

**Disclosure (kept in the module docstring and in the section note):** the
triple overlap is a *descent-formalization construction*, not a verbatim Vasiu
definition.  Vasiu §4.3.6(3) reduces to two components and introduces only
`R_12 = R/(I_1+I_2)`; the triple base is what a general affine-descent cocycle
condition is stated over, inferred from the component geometry.

Commuting triangles proved:

```text
overlapToTripleLeft   ∘ componentToOverlapLeft  i j = componentToTriple
overlapToTripleMiddle ∘ componentToOverlapLeft  i k = componentToTriple
overlapToTripleLeft   ∘ componentToOverlapRight i j
      = overlapToTripleRight ∘ componentToOverlapLeft  j k
overlapToTripleMiddle ∘ componentToOverlapRight i k
      = overlapToTripleRight ∘ componentToOverlapRight j k
overlapToTripleLeft   ∘ overlapQuotient           = tripleOverlapQuotient
```

---

## 6. Anti-collapse example

`R = ℚ[x, y] = MvPolynomial (Fin 2) ℚ`, `I₁ = (x)`, `I₂ = (y)`, presented as a
family `exampleFamily : Fin 2 → Ideal R` so that the generic layer applies
verbatim.  Proved:

| statement | meaning |
| --- | --- |
| `X_one_notMem_xIdeal`, `X_zero_notMem_yIdeal` | `R/I₁` still sees `y`, `R/I₂` still sees `x` |
| `one_notMem_overlapIdeal` | `R/(I₁+I₂) ≅ ℚ` is a nonzero ring |
| `xIdeal_ne_yIdeal`, `overlapIdeal_ne_xIdeal`, `overlapIdeal_ne_yIdeal`, `xIdeal_ne_bot`, `overlapIdeal_ne_top` | the four rings are four distinct quotients of `R`, none of them `R` and none of them zero |
| `Nontrivial (componentBase exampleFamily 0)`, `Nontrivial (overlapBase exampleFamily 0 1)` | instances |
| `componentQuotient_not_injective` | `R ↠ R/I₁` genuinely kills `x` |
| `componentToOverlapLeft_not_injective` | `R/I₁ ↠ R/(I₁+I₂)` genuinely kills the class of `y` |
| `antiCollapse_summary` | the five ideal-level separations in one statement |

So `R`, `R/I₁`, `R/I₂`, `R/(I₁+I₂)` are `ℚ[x,y]`, `ℚ[y]`, `ℚ[x]`, `ℚ` and no
two of them may be identified.

Note that this example does **not** satisfy `⋂ I_i = 0` (here `I₁ ∩ I₂ = (xy)`);
it is an anti-collapse witness for the base rings only, not a model of Vasiu's
component family.

---

## 7. Regression

A new guard at the end of `RequestProject/Audit/GateTests.lean` fails the build
if:

* any of `ComponentBase`, `OverlapBase`, `TripleOverlapBase`, the generic layer
  (`componentBase`, `overlapIdeal`, `overlapBase`, `tripleOverlapBase`, the four
  restriction maps, `overlapBaseComm`, the triangles) or the anti-collapse
  example disappears;
* the elaborated value of any of the three package base rings stops having head
  `HasQuotient.Quotient` after reducible whnf — in particular if the overlap
  base is again defined as `D.R`;
* `OverlapBase` stops mentioning `quotientIdeal`, or stops using **both** of its
  index arguments;
* `QuotientBaseGeometry.overlapIdeal` stops being the ideal sum `I_i ⊔ I_j`.

The head-reduction and index-occurrence checks were exercised on deliberately
wrong fixtures (`FakeBase (R) (I) (_i _j) := R` versus
`RealBase … := R ⧸ (I i ⊔ I j)`): the wrong one reports `isQuotient=false`,
`usesLastArg=false`, so the gate is not a no-op.  A direct in-place experiment
that redefined `OverlapBase := D.R` in the source module is additionally caught
one layer earlier, by type errors in the canonical restriction maps.

No gate was widened and no suppression was added.

---

## 8. Verification

```text
lake build RequestProject.Conditional.AE3QuotientBase   -- success, no sorry
lake build RequestProject.Audit.GateTests               -- success, guard logs its message
./scripts/run_semantic_gates.sh                          -- 0 errors, 0 warnings
rg -n 'PANIC|loose bvar|lean_panic_fn' AUDIT/build.log   -- no match
lake build                                               -- success
```

## 9. Status after this prompt

```text
quotient-base geometry (rings and maps)      : constructed, proved
local closure groups over R/I_i              : NOT migrated (Prompt 2)
pairwise overlap groups over R/(I_i+I_j)     : NOT migrated (Prompt 3)
overlap / triple coordinate algebras         : NOT migrated (Prompt 4)
reduced overlap / nilradical                 : NOT audited yet (Prompt 5)
```

No Moonen/Vasiu endpoint was strengthened in this round.  Target H remains
closed, Target O remains open, Target M remains open.
