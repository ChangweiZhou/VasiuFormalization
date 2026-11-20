import RequestProject.Conditional.GSTFiniteLevel
import RequestProject.Foundations.PurityDimensionTwo

/-!
# Discharging the purity interface `AffinePurityInput` in proved cases

The conditional interface `Verified.AffinePurityInput V A B π`
(= `Conditional.ZariskiNagataPurityConsequence V A B π`) asks: *if `A → B` has a non-étale
prime, it has one whose contraction to `A` has height one.*  This file proves it, under
genuine hypotheses, in two cases:

* `affinePurityInput_of_basis` — `A` a Noetherian domain, `B` a **finite free** `A`-algebra,
  generically étale away from `π`.  (Discriminant purity:
  `Foundations.exists_height_one_branch_prime_of_basis`.)
* `affinePurityInput_of_normal_dim_two` — `A` a two-dimensional regular local ring (stated as:
  Noetherian local integrally closed domain, `𝔪 = (x, y)`, `ht 𝔪 = 2`), `B` a finite
  `A`-algebra which is an integrally closed domain with `A → B` injective, generically étale
  away from `π`.  (Zariski–Nagata purity in dimension two, Stacks 0BMA:
  `Foundations.free_of_normal_over_regular_dim_two` + discriminant purity.)

and removes the purity hypothesis from the finite-level theorem
`Conditional.gst_finiteLevel_conditional` in the free case
(`gst_finiteLevel_of_free`, `gst_preabelian_finiteLevel_of_free`).

The general Zariski–Nagata theorem (regular base of arbitrary dimension, Stacks 0BMB) is
**not** proved here; see `SOURCE_LEDGER.md` §2.
-/

namespace VasiuICM.Conditional

open IsLocalRing

variable {V A B : Type*} [CommRing V] [CommRing A] [CommRing B]
  [Algebra V A] [Algebra V B] [Algebra A B] [IsScalarTower V A B]

/-- Generic étaleness away from `π` (with `π ≠ 0` in the domain `A`) gives étaleness above the
unique minimal prime `⊥` of `A`. -/
theorem isEtaleAt_of_comap_eq_bot [IsDomain A] {π : V} (hπ : algebraMap V A π ≠ 0)
    (hGeneric : Verified.GenericallyEtaleAwayUniformizer V A B π)
    (q : Ideal B) [q.IsPrime] (hq : q.comap (algebraMap A B) = ⊥) :
    Algebra.IsEtaleAt A q := by
  apply hGeneric q
  intro h
  rw [IsScalarTower.algebraMap_apply V A B] at h
  have : algebraMap V A π ∈ q.comap (algebraMap A B) := h
  rw [hq, Ideal.mem_bot] at this
  exact hπ this

/-- **Purity for finite free covers discharges `AffinePurityInput`.** -/
theorem affinePurityInput_of_basis [IsNoetherianRing A] [IsDomain A] {π : V}
    (hπ : algebraMap V A π ≠ 0)
    (hGeneric : Verified.GenericallyEtaleAwayUniformizer V A B π)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A B) :
    ZariskiNagataPurityConsequence V A B π where
  branch_prime hbr :=
    Foundations.exists_height_one_branch_prime_of_basis b
      (fun q _ hq => by
        rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hq
        exact isEtaleAt_of_comap_eq_bot hπ hGeneric q hq) hbr

/-- **Zariski–Nagata purity in dimension two discharges `AffinePurityInput`.**  Over a
two-dimensional regular local ring `A` (Noetherian local integrally closed domain with
`𝔪 = (x, y)` of height `2`), for `B` a finite `A`-algebra that is an integrally closed domain
with `A → B` injective, generically étale away from `π`. -/
theorem affinePurityInput_of_normal_dim_two [IsLocalRing A] [IsNoetherianRing A] [IsDomain A]
    [IsIntegrallyClosed A] [IsDomain B] [IsIntegrallyClosed B] [Module.Finite A B]
    [FaithfulSMul A B] {x y : A}
    (hm : maximalIdeal A = Ideal.span {x, y}) (hdim : (maximalIdeal A).height = 2)
    {π : V} (hπ : algebraMap V A π ≠ 0)
    (hGeneric : Verified.GenericallyEtaleAwayUniformizer V A B π) :
    ZariskiNagataPurityConsequence V A B π where
  branch_prime hbr :=
    Foundations.exists_height_one_branch_prime_dim_two hm hdim
      (fun q _ hq => isEtaleAt_of_comap_eq_bot hπ hGeneric q hq) hbr

/-- **Finite-level theorem with purity discharged (free case).**  The conditional theorem
`gst_finiteLevel_conditional` with its purity hypothesis replaced by a finite `A`-basis of `B`
(over a Noetherian base). -/
theorem gst_finiteLevel_of_free [IsDomain A] [IsNoetherianRing A]
    [Algebra.FinitePresentation A B]
    {π : V} (hπ : algebraMap V A π ≠ 0)
    (hGeneric : Verified.GenericallyEtaleAwayUniformizer V A B π)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A B)
    (hLifted : Verified.LiftedEtaleLocusMeetsEveryVerticalComponent V A B π) :
    Algebra.Etale A B :=
  gst_finiteLevel_conditional hπ hGeneric (affinePurityInput_of_basis hπ hGeneric b) hLifted

/-- **Preabelian finite-level conclusion with purity discharged (free case).** -/
theorem gst_preabelian_finiteLevel_of_free {G : Type*} [IsDomain A] [IsNoetherianRing A]
    [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.FinitePresentation A B]
    {π : V} (hπ : algebraMap V A π ≠ 0)
    (hGeneric : Verified.GenericallyEtaleAwayUniformizer V A B π)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A B)
    (D : Verified.FiniteGaloisAlgebraData A B G)
    (hLift : OneKummerLiftPerVerticalComponent V A B π) :
    Verified.IsFiniteEtaleAlgebra A B :=
  gst_preabelian_finiteLevel_conditional hπ hGeneric (affinePurityInput_of_basis hπ hGeneric b)
    D hLift

/-- **Finite-level theorem with purity discharged over a two-dimensional regular local
base** (normal `B`). -/
theorem gst_finiteLevel_of_normal_dim_two [IsLocalRing A] [IsNoetherianRing A] [IsDomain A]
    [IsIntegrallyClosed A] [IsDomain B] [IsIntegrallyClosed B] [Module.Finite A B]
    [FaithfulSMul A B] [Algebra.FinitePresentation A B] {x y : A}
    (hm : maximalIdeal A = Ideal.span {x, y}) (hdim : (maximalIdeal A).height = 2)
    {π : V} (hπ : algebraMap V A π ≠ 0)
    (hGeneric : Verified.GenericallyEtaleAwayUniformizer V A B π)
    (hLifted : Verified.LiftedEtaleLocusMeetsEveryVerticalComponent V A B π) :
    Algebra.Etale A B :=
  gst_finiteLevel_conditional hπ hGeneric
    (affinePurityInput_of_normal_dim_two hm hdim hπ hGeneric) hLifted

end VasiuICM.Conditional
