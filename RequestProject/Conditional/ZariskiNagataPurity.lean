import RequestProject.Verified.FiniteCoverElimination

/-!
# Zariski–Nagata purity: the conditional interface (protocol §9, §15)

Vasiu's finite-cover argument invokes **purity of the branch locus**
(`[Gr2, Exp. X, Thm. 3.4 (i)]`, SGA 2 / Zariski–Nagata).  In the affine setting
its operative consequence over the concrete extension `A → B` is exactly the
structured datum `VasiuICM.Verified.AffinePurityInput`:

> if the non-étale locus of `A → B` is nonempty, it contains a prime whose base
> contraction has height one.

This file records that interface (protocol §9) and the honest documentation
required by protocol §15.

## Status (protocol §9, §15)

* This is **not** a proof of purity.  It is the exact scheme-theoretic
  *consequence* of Zariski–Nagata purity that Vasiu needs, stated as a hypothesis
  to be discharged later.
* It states only the codimension-one conclusion (a height-one branch prime).  It
  does **not** package the stronger conclusion "some special-fibre component lies
  in the branch locus"; that conclusion is *derived* in
  `etale_of_purity_and_all_vertical_branches_etale`.
* See `SOURCE_LEDGER.md` for the actual SGA 2 statement, its hypotheses
  (regularity, Noetherianity, normality, finite type, generic étaleness), and the
  reduction from that theorem to this branch-prime interface.
-/

namespace VasiuICM.Conditional

/-- **Conditional Zariski–Nagata purity interface** (protocol §9, deliverable 10).

An alias for `Verified.AffinePurityInput`, emphasizing that this is the
conditional purity input: the scheme-theoretic consequence of Zariski–Nagata
purity required by Vasiu, phrased over the concrete extension `A → B` as
"a nonempty non-étale locus contains a height-one branch prime". -/
abbrev ZariskiNagataPurityConsequence
    (V A B : Type*) [CommRing V] [CommRing A] [CommRing B]
    [Algebra V A] [Algebra V B] [Algebra A B] (π : V) :=
  Verified.AffinePurityInput V A B π

end VasiuICM.Conditional
