import RequestProject.Verified.SectionedQuadraticNormalization
import RequestProject.Verified.FiniteTwoGroupSeries

/-!
# Open targets around the sectioned quadratic stage (protocol §2, §11–12, §14)

This module collects the **precise but unproved** interfaces attached to the
sectioned quadratic local lemma.  Nothing here is claimed to be proved:

* `SectionedFiniteNormalizationSkeleton` — the *demoted* form of the earlier
  `SectionedQuadraticNormalizationData` (protocol §2).  It records only a finite
  integral normal algebra `E/R` together with a section `E → V`; it does **not**
  describe a quadratic normalization (no generic quadratic extension, no square
  root, no identification of `Frac(E)`, no generic étaleness).  The genuine
  quadratic data now lives in
  `VasiuICM.Verified.ActualSectionedQuadraticNormalizationData`.

* `sectioned_quadratic_normalization_isEtale_conjecture` — the *target*
  conjecture of protocol §11–12 / deliverable 11: from actual sectioned
  quadratic normalization data (and `2` a unit) the cover `R → E` is finite
  étale.  It is stated here as a `Prop`-valued conjecture (not a theorem): the
  main verified consequence is that the *ramified* class is impossible
  (`Verified.ActualSectionedQuadraticNormalizationData.sectioned_quadratic_squareclass_is_unramified`),
  but the integral-closure-uniqueness identification `E ≃ R[T]/(T²-u)` that
  would upgrade this to étaleness is not formalized.

* `TwoGroupInvariantTowerData` — the *precise open interface* for the future
  `2`-group invariant-ring tower `B^{G₀} ⊆ ⋯ ⊆ B^{Gₙ}` (protocol §14 /
  deliverable 12).  Its group-series backbone is the **verified**
  `Verified.finite_twoGroup_has_indexTwo_subnormalSeries`; the ring-tower and
  quadratic-stage content is recorded as data, not proved.

Sources: `Va2_2003.tex` §6.8 (Lemma 6.8.1) and `GST_src/ST.tex` §8.2.
-/

namespace VasiuICM.OpenTargets

open scoped Pointwise

/-- **Demoted skeleton: sectioned finite normalization** (protocol §2).

This is the earlier `SectionedQuadraticNormalizationData`, renamed and demoted to
`Open` because it does **not** describe a quadratic normalization.  It records
only:

* a base DVR `V` with a uniformizer;
* a finite integral normal `R`-algebra `E` (`finite`, `integral`, `normalE`);
* an `R`-algebra section `sec : E → V`.

It contains no quadratic generic extension, no square-class representative, no
square-root generator, no identification of `Frac(E)`, no generic étaleness, and
no relation to an `AdjoinRoot` algebra.  The genuine data with all of this is
`Verified.ActualSectionedQuadraticNormalizationData`. -/
structure SectionedFiniteNormalizationSkeleton
    (V R E : Type*) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CommRing E] [IsDomain E]
    [Algebra V R] [Algebra R E] [Algebra R V] where
  /-- The uniformizer of the base DVR `V`. -/
  uniformizer : V
  /-- It is a uniformizer (irreducible). -/
  uniformizer_irreducible : Irreducible uniformizer
  /-- `E` is module-finite over `R`. -/
  finite : Module.Finite R E
  /-- `E` is integral over `R`. -/
  integral : Algebra.IsIntegral R E
  /-- `E` is normal (integrally closed). -/
  normalE : IsIntegrallyClosed E
  /-- The `R`-compatible section `E → V`. -/
  sec : E →ₐ[R] V

/-! **Resolved (protocol §11–12, deliverable 11).**  The former
`sectioned_quadratic_normalization_isEtale_conjecture` is now the *proved* theorem
`VasiuICM.Verified.sectioned_quadratic_normalization_isEtale`
(in `RequestProject/Verified/SectionedQuadraticEtale.lean`): from actual sectioned
quadratic normalization data with `2 ∈ Rˣ`, the cover `R → E` is `Algebra.Etale R E`.
The identification `E ≃ R[T]/(T²-u)` (unit case) / `E ≃ R` (trivial component) via
integral-closure uniqueness is fully formalized there. -/

/- **Open interface (protocol §14, deliverable 12): the `2`-group invariant-ring
tower** (historical description of the superseded structure).

Records the data of Vasiu's ascending invariant-ring tower
`B^{G₀} ⊆ B^{G₁} ⊆ ⋯ ⊆ B^{Gₙ}` attached to a finite `2`-group `G` acting on a
domain `B` over the base DVR `V`, together with an `R`-algebra-style section on
the top ring.  The group-theoretic backbone (`H`, `H_zero`, `H_last`, `H_step`)
is exactly the **verified** index-two subnormal series
`Verified.finite_twoGroup_has_indexTwo_subnormalSeries`; the ring-tower content
is *data*, not theorems, since proving all invariant-ring tower properties is
deferred (protocol §14) until the quadratic stage is complete (which it now is).

Fields:

* `n`, `card_eq` — `G` is a finite `2`-group of order `2ⁿ`;
* `H`, `H_zero`, `H_last`, `H_step` — the index-two subnormal series
  `G = H₀ ▷ H₁ ▷ ⋯ ▷ Hₙ = 1`;
* `invRing i := FixedPoints.subring B (H i)` — the invariant subrings;
* `invRing_mono` — the tower inclusions `B^{H i} ⊆ B^{H (i+1)}` (larger subgroup
  ⇒ smaller invariant ring, so the invariant rings *increase* as `i` grows since
  `H i` decreases);
* `sec` — a section on the top ring `B`;
* `adjacent_degree_two` — the group-theoretic incarnation of "nontrivial adjacent
  generic extensions are quadratic": each step has relative index `2`. -/
/- **Superseded (protocol §7–8).**  The former `TwoGroupInvariantTowerData` stored
the tower inclusion `invRing_mono` and the endpoints as *fields*.  It is replaced
by the verified `VasiuICM.Verified.TwoGroupTower` (in
`RequestProject/Verified/TwoGroupTower.lean`), where the invariant subrings
`invRing i = B^{H i}`, their monotonicity `invRing_mono`, and the endpoints
`invRing_zero : A₀ = B^G` and `invRing_last : Aₙ = B` are *derived theorems*
(`invariantSubring_mono_of_subgroup_le`, `fixedPoints_top_eq_group`,
`fixedPoints_bot_eq_top`), together with `TwoGroupTower.exists_of_card`.  The
group-theoretic backbone remains `finite_twoGroup_has_indexTwo_subnormalSeries`
(restated as `twoGroupInvariantTowerData_series_exists` below). -/

/-- The group series inside `TwoGroupInvariantTowerData` is exactly the verified
index-two subnormal series of a finite `2`-group: any finite `2`-group provides
the group-theoretic backbone required by the interface. -/
theorem twoGroupInvariantTowerData_series_exists
    {G : Type*} [Group G] [Finite G] {n : ℕ} (hG : Nat.card G = 2 ^ n) :
    ∃ H : ℕ → Subgroup G,
      H 0 = ⊤ ∧ H n = ⊥ ∧
      ∀ i, i < n → (H (i + 1) ≤ H i ∧
        ((H (i + 1)).subgroupOf (H i)).Normal ∧
        (H (i + 1)).relIndex (H i) = 2) :=
  Verified.finite_twoGroup_has_indexTwo_subnormalSeries hG

end VasiuICM.OpenTargets
