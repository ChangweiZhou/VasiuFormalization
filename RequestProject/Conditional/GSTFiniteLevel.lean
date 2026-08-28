import RequestProject.Conditional.ZariskiNagataPurity
import RequestProject.Verified.GaloisElimination
import RequestProject.Conditional.ComponentwiseKummerInput

/-!
# Historical conditional Kummer finite-level route

The Kummer-based theorem below is retained for compatibility. The preferred theorem is `gst_preabelian_finiteLevel_of_density_wittLifts_and_purity`.

# `GST` finite-level conclusion, conditional on purity (protocol §14, deliverable 14)

This file states the **conditional finite-level assembly** of `GST` Corollary
8.2.3 over one fixed finite ring extension `A → B`, and — crucially (protocol §14)
— it **invokes** the verified affine elimination theorem
`Verified.etale_of_purity_and_all_vertical_branches_etale` inside its proof.
A theorem that is merely *imported* does not count as integrated; this assembly is
the logical consumer that makes the affine theorem *used*.

## What `GST` Corollary 8.2.3 says (finite level), and what remains open

Corollary 8.2.3 concludes that the finite normalization `𝒩₁ → 𝒩` is finite étale,
using: generic étaleness, ordinary-locus density (Proposition 8.2.2), Zariski–
Nagata purity, and the Galois/pro-2 structure of the cover.  In this repository:

* the **affine core** — generic étaleness + purity (height-one branch prime) +
  componentwise vertical control ⟹ finite étale — is *proved*
  (`etale_of_purity_and_all_vertical_branches_etale`), and is invoked below;
* **purity** remains the conditional interface `AffinePurityInput`
  (`Conditional/ZariskiNagataPurity.lean`);
* **ordinary-locus density** (Proposition 8.2.2) remains `Open`
  (`Open/GSTOrdinaryDensity.lean`);
* the **Galois/pro-2 propagation** needed to establish
  `LiftedEtaleLocusMeetsEveryVerticalComponent` from a single Witt-vector lift is
  now *proved* (`Verified/GaloisPropagation.lean`,
  `Verified/GaloisElimination.lean`); the remaining conditional input is the
  componentwise Kummer/Witt lift interface
  (`Conditional/ComponentwiseKummerInput.lean`).

## Honest scope

The following are **not** proved here (protocol §1): construction of a branch
locus from a finite morphism as a scheme; verticality of the branch locus from
generic-fibre étaleness at the scheme level; the codimension-one consequence of
purity itself; identification of vertical codimension-one subsets with special-
fibre components at the scheme level; globalization of local Kummer presentations;
and the full finite-level conclusion of `GST`, Corollary 8.2.3.  The theorem below
is the *conditional affine finite-level* statement, not that capstone.
-/

namespace VasiuICM.Conditional

/-- **`GST` finite-level conclusion (conditional affine form)** (protocol §14,
deliverable 14).

Over a base DVR `V` (uniformizer `π`, acting nontrivially on the domain `A`), a
finitely presented extension `A → B` that is generically étale away from `π`,
satisfies the conditional Zariski–Nagata purity interface, and satisfies the
componentwise vertical-control interface, is **étale** (`Algebra.Etale A B`).

Note the conclusion is `Algebra.Etale A B`; this theorem does **not** by itself
assert module-finiteness, so it should not be called "finite étale".  The
module-finite bundling is `gst_preabelian_finiteLevel_conditional`, which
concludes `IsFiniteEtaleAlgebra A B`.

This restates `GST`'s finite-level conclusion in the affine setting, keeping
purity and componentwise control as the two explicit conditional inputs.  Its
proof **invokes** the verified affine elimination theorem
`Verified.etale_of_purity_and_all_vertical_branches_etale`, so the latter is
logically used, not merely imported. -/
theorem gst_finiteLevel_conditional
    {V A B : Type*} [CommRing V] [CommRing A] [CommRing B] [IsDomain A]
    [Algebra V A] [Algebra V B] [Algebra A B] [IsScalarTower V A B]
    [Algebra.FinitePresentation A B]
    {π : V} (hπ : algebraMap V A π ≠ 0)
    (hGeneric : Verified.GenericallyEtaleAwayUniformizer V A B π)
    (hPurity : ZariskiNagataPurityConsequence V A B π)
    (hLifted : Verified.LiftedEtaleLocusMeetsEveryVerticalComponent V A B π) :
    Algebra.Etale A B :=
  Verified.etale_of_purity_and_all_vertical_branches_etale hπ hGeneric hPurity hLifted

/-- **`GST` preabelian finite-level conclusion via the full Galois/Kummer chain**
(protocol §14, §15, deliverable 14).

This is the conditional finite-level theorem whose proof invokes the *complete*
new verified chain rather than assuming the strong all-branches hypothesis
directly.  Over a base DVR `V` (uniformizer `π`, acting nontrivially), for a
finitely presented extension `A → B` carrying finite `A`-linear Galois data `D`,
if

* `A → B` is generically étale away from `π` (`hGeneric`),
* the conditional Zariski–Nagata purity interface holds (`hPurity`), and
* there is one Kummer/Witt lift per special-fibre component (`hLift`),

then `A → B` is a **finite étale** cover (`IsFiniteEtaleAlgebra A B`).

The proof strings together the verified results:

1. `Conditional.allVerticalBranchesEtale_of_galois_and_oneKummerLift` — the local
   Kummer presentation makes one branch per component étale, and Galois
   transitivity (`all_branches_etale_of_one`) propagates étaleness to all
   branches;
2. `Verified.etale_of_purity_and_all_vertical_branches_etale` — purity plus
   all-branches control forces `A → B` étale;
3. `D.finite` supplies module-finiteness, so the conclusion is genuine finite
   étaleness. -/
theorem gst_preabelian_finiteLevel_conditional
    {V A B G : Type*} [CommRing V] [CommRing A] [CommRing B] [IsDomain A]
    [Algebra V A] [Algebra V B] [Algebra A B] [IsScalarTower V A B]
    [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.FinitePresentation A B]
    {π : V} (hπ : algebraMap V A π ≠ 0)
    (hGeneric : Verified.GenericallyEtaleAwayUniformizer V A B π)
    (hPurity : ZariskiNagataPurityConsequence V A B π)
    (D : Verified.FiniteGaloisAlgebraData A B G)
    (hLift : Conditional.OneKummerLiftPerVerticalComponent V A B π) :
    Verified.IsFiniteEtaleAlgebra A B :=
  { finite := D.finite
    etale :=
      Verified.etale_of_purity_and_all_vertical_branches_etale hπ hGeneric hPurity
        (Conditional.allVerticalBranchesEtale_of_galois_and_oneKummerLift D hLift) }

end VasiuICM.Conditional
