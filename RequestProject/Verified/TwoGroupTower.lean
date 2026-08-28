import Mathlib.Algebra.Algebra.Subalgebra.Operations
import RequestProject.Verified.FiniteTwoGroupSeries

/-!
# The finite `2`-group invariant-ring tower (protocol §7–8; deliverables 12)

This file provides the *verified* backbone of Vasiu's ascending invariant-ring
tower `B^{H₀} ⊆ B^{H₁} ⊆ ⋯ ⊆ B^{Hₙ}` attached to a finite `2`-group `G` acting
on a commutative ring `B` (`Va2_2003.tex` §6.8 / `GST_src/ST.tex` §8.2).

Unlike the earlier `OpenTargets.TwoGroupInvariantTowerData` (which *stored*
`invRing_mono` as a field), here the tower monotonicity and endpoints are
**derived theorems**:

* `invariantSubring_mono_of_subgroup_le` (protocol §7) — a larger subgroup has a
  smaller invariant subring; monotonicity of `H ↦ B^H`.
* `fixedPoints_bot_eq_top` (protocol §8, top of the tower) — `B^{1} = B`.
* `fixedPoints_top_eq_group` (protocol §8, bottom of the tower) —
  `B^{⊤} = B^{G}`, identifying `A₀` with the invariant base `A = B^G`.
* `TwoGroupTower` — the tower data derived from one finite `2`-group action, with
  `invRing_mono`, `invRing_last`, `invRing_zero` proved, not assumed.
* `TwoGroupTower.exists_of_card` — existence from any finite `2`-group, using the
  verified `finite_twoGroup_has_indexTwo_subnormalSeries`.
-/

namespace VasiuICM.Verified

/-- **Monotonicity of the invariant subring** (protocol §7).

If `H₂ ≤ H₁` as subgroups of `G`, then the invariant subring for the larger
subgroup `H₁` is contained in that for the smaller subgroup `H₂`:
`B^{H₁} ⊆ B^{H₂}`.  (An element fixed by all of `H₁` is a fortiori fixed by the
subset `H₂`.)  This is the derived form of the tower inclusion. -/
theorem invariantSubring_mono_of_subgroup_le {B G : Type*} [Ring B] [Group G]
    [MulSemiringAction G B] {H₁ H₂ : Subgroup G} (h : H₂ ≤ H₁) :
    FixedPoints.subring B H₁ ≤ FixedPoints.subring B H₂ := by
  intro b hb g
  exact hb ⟨(g : G), h g.2⟩

/-- **Top of the tower: `B^{1} = B`** (protocol §8).

The invariant subring of the trivial subgroup `⊥` is the whole ring: everything
is fixed by the identity alone. -/
theorem fixedPoints_bot_eq_top {B G : Type*} [Ring B] [Group G]
    [MulSemiringAction G B] :
    FixedPoints.subring B (⊥ : Subgroup G) = ⊤ := by
  ext b
  simp only [Subring.mem_top, iff_true]
  intro g
  obtain ⟨g, hg⟩ := g
  rw [Subgroup.mem_bot] at hg
  subst hg
  simp

/-- **Bottom of the tower: `B^{⊤} = B^{G}`** (protocol §8).

The invariant subring of the full subgroup `⊤ : Subgroup G` coincides with the
invariant subring of the whole group `G`, identifying `A₀ = B^{H₀}` with the
invariant base `A = B^G`. -/
theorem fixedPoints_top_eq_group {B G : Type*} [Ring B] [Group G]
    [MulSemiringAction G B] :
    FixedPoints.subring B (⊤ : Subgroup G) = FixedPoints.subring B G := by
  ext b
  constructor
  · intro hb g
    exact hb ⟨g, Subgroup.mem_top g⟩
  · intro hb g
    exact hb (g : G)

/-- **The verified finite `2`-group invariant-ring tower** (protocol §7–8).

Data derived from a single finite `2`-group `G` acting on a commutative ring `B`:
the length `n`, the index-two subnormal series `H` (`H₀ = ⊤ ▷ ⋯ ▷ Hₙ = 1`), and
the order fact `|G| = 2ⁿ`.  The invariant subrings `invRing i = B^{H i}`, their
monotonicity, and their endpoints are provided as **theorems** (`invRing_mono`,
`invRing_last`, `invRing_zero`), not as stored fields. -/
structure TwoGroupTower (B G : Type*) [CommRing B] [Group G] [Finite G]
    [MulSemiringAction G B] where
  /-- The length of the `2`-group series. -/
  n : ℕ
  /-- `|G| = 2ⁿ`. -/
  card_eq : Nat.card G = 2 ^ n
  /-- The subnormal series of subgroups. -/
  H : ℕ → Subgroup G
  /-- `H 0 = G`. -/
  H_zero : H 0 = ⊤
  /-- `H n = 1`. -/
  H_last : H n = ⊥
  /-- Each step is index-two and normal. -/
  H_step : ∀ i, i < n →
    H (i + 1) ≤ H i ∧
    ((H (i + 1)).subgroupOf (H i)).Normal ∧
    (H (i + 1)).relIndex (H i) = 2

namespace TwoGroupTower

variable {B G : Type*} [CommRing B] [Group G] [Finite G] [MulSemiringAction G B]

/-- The `i`-th invariant subring `A_i = B^{H i}`. -/
def invRing (T : TwoGroupTower B G) (i : ℕ) : Subring B :=
  FixedPoints.subring B (T.H i)

/-- **Derived tower inclusion** (protocol §7): `A_i ⊆ A_{i+1}` (the invariant
rings increase as `i` grows, since `H i` decreases).  Proved from `H (i+1) ≤ H i`
via `invariantSubring_mono_of_subgroup_le`; not stored as a field. -/
theorem invRing_mono (T : TwoGroupTower B G) {i : ℕ} (hi : i < T.n) :
    T.invRing i ≤ T.invRing (i + 1) :=
  invariantSubring_mono_of_subgroup_le (B := B) (T.H_step i hi).1

/-- **Bottom endpoint** (protocol §8): `A_n = B` (`H n = ⊥`). -/
theorem invRing_last (T : TwoGroupTower B G) : T.invRing T.n = ⊤ := by
  rw [invRing, T.H_last, fixedPoints_bot_eq_top]

/-- **Top endpoint** (protocol §8): `A_0 = B^{G}` (`H 0 = ⊤`). -/
theorem invRing_zero (T : TwoGroupTower B G) :
    T.invRing 0 = FixedPoints.subring B G := by
  rw [invRing, T.H_zero, fixedPoints_top_eq_group]

/-- **Order-two adjacent quotient** (protocol §10).

For each step, the quotient group `Q_i = H_i / H_{i+1}` (formed from the normal
subgroup `(H_{i+1}).subgroupOf (H_i)`, normality supplied by `H_step`) has order
exactly `2`.  This is the order-two quotient action underlying "each nontrivial
adjacent generic stage is quadratic"; derived from the relative index `2`, not
stored. -/
theorem adjacentQuotient_card_eq_two (T : TwoGroupTower B G) {i : ℕ} (hi : i < T.n) :
    Nat.card ((T.H i) ⧸ ((T.H (i + 1)).subgroupOf (T.H i))) = 2 := by
  rw [← Subgroup.index_eq_card]
  exact (T.H_step i hi).2.2

/-- The adjacent quotient subgroup is normal (from `H_step`), so `Q_i` is a group. -/
theorem adjacentQuotient_normal (T : TwoGroupTower B G) {i : ℕ} (hi : i < T.n) :
    ((T.H (i + 1)).subgroupOf (T.H i)).Normal :=
  (T.H_step i hi).2.1

/-- **Existence** (protocol §7): every finite `2`-group action yields such a
tower, via the verified `finite_twoGroup_has_indexTwo_subnormalSeries`. -/
theorem exists_of_card {n : ℕ} (hG : Nat.card G = 2 ^ n) :
    Nonempty (TwoGroupTower B G) := by
  obtain ⟨H, h0, hlast, hstep⟩ :=
    finite_twoGroup_has_indexTwo_subnormalSeries (G := G) hG
  exact ⟨⟨n, hG, H, h0, hlast, hstep⟩⟩

end TwoGroupTower

end VasiuICM.Verified
