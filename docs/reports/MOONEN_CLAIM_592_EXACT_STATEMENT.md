> **STATUS ROLLBACK.**  The headline verdicts in this document are withdrawn.
> `PROJECT_STATUS.md` is authoritative.  Every Moonen-facing endpoint in this
> repository is classified **blueprint**: it specifies what must be supplied to
> prove the corresponding claim and is quantified over abstract semantic
> signatures whose meaning the caller chooses.  Read "proved", "resolved",
> "closed" or "final" below as "blueprint" unless `PROJECT_STATUS.md` says
> otherwise.  Target M (actual Shimura-theoretic instantiation) is open.

# Moonen Claim 5.9.2 — source statement and corrected formal endpoint

## Source availability and transcription policy

The project archive does not contain Moonen's original article or a verbatim
copy of Claim 5.9.2.  Therefore this file does **not** invent a quotation and
does not label a reconstruction as verbatim.  A literal transcription of
Moonen's wording still requires the original source to be supplied.

The source material present in the archive identifies the mathematical content
used by Claim 5.9.2 as Vasiu's reductive schematic-closure assertion, and records
that the original assertion must be replaced by corrected AE.3.  The exact
formal endpoint implemented in `RequestProject/MoonenClaim592Core.lean` is given
below.

## 1. Moonen Claim 5.9.2 (content represented in this archive)

Under the hypotheses used in Moonen's application, the schematic closure of
the relevant generic reductive group in the integral linear representation is
a reductive group scheme.  In the corrected formal endpoint this is expressed
more explicitly: the descended affine group is smooth and reductive, and its
represented image equals that schematic closure.

This paragraph is a mathematical reconstruction from the archive's audit and
is **not claimed to be a verbatim quotation**.

## 2. Vasiu proposition to which the claim refers

The archive identifies the invoked result as the reductive-closure endpoint of
Vasiu, *Va2*, Proposition 4.3.6(3), with the closure conclusion also tracked as
Proposition 4.3.10(b).  The original source text itself is not included, so an
exact quotation cannot be supplied here.  Its represented content is that
local reductive group schemes over the quotient pieces, once identified on
overlaps, descend to a smooth reductive global group whose represented image is
the schematic closure of the generic group.

## 3. Corrected AE.3 proposition and strengthened hypotheses

The corrected proposition used here has three explicit alternatives:

1. the maximal torus is recoverable from its `p`-Lie data;
2. the relevant overlap has equal characteristic zero;
3. the special-fibre groups are semisimple, the residue characteristic is odd
   and in the required numerical range, and the projector-defined
   `AUT^{ss}` is smooth of the correct dimension.

In case 3, overlap compatibility is obtained in two stages:

- equality over the reduced overlap through odd-prime standard-`sl₂` central
  isogenies, maximal-torus transfer, numerical torus recovery, normalized root
  factors, and the SGA 3 big cell;
- alignment through the nilpotent thickening by finite induction on actual
  `N^j End(M)` congruence layers.

The compatible local affine groups are then passed through the exact standard
affine-group descent/effectivity interface.  Standard smoothness and
reductivity descent and standard closure minimality/density give the endpoint.

## 4. Precise difference between original and corrected forms

The original invocation did not expose the additional alternatives and the
special-fibre/nilpotent overlap argument needed in the semisimple case.  The
corrected form does not assert unconditional overlap compatibility.  It
requires one of the three alternatives above, and in the semisimple branch it
requires the explicitly indexed `AUT^{ss}`, maximal-torus, normalized-root,
SGA 3, smooth lifting, and maximal-torus-transition inputs.

## Concrete Lean proposition

`MoonenClaim592Corrected D C` is definitionally
`AE3CorrectedReductiveClosure D C`.  After constructing compatibility from the
selected case, this unfolds to:

```text
IsSmoothAffineGroup descendedAffineGroup
∧ IsReductiveAffineGroup descendedAffineGroup
∧ representedGroupImage = schematicClosure.
```

Thus no arbitrary proposition called `Claim592` occurs in the public endpoint.
