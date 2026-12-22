import RequestProject.Verified.TwoGroupTowerAlgebra
import Mathlib

/-!
# The adjacent order-two quotient action on the stage rings
(protocol Phase I §5–§8; addendum §5)

For a finite `2`-group `G` acting on a commutative ring `B`, with the verified
index-two subnormal series `H₀ = ⊤ ▷ ⋯ ▷ Hₙ = 1` (`TwoGroupTower`), this file
constructs the *actual* order-two quotient action of `Q_i = H_i / H_{i+1}` on the
adjacent stage ring `A_{i+1} = B^{H_{i+1}}` and proves that its ring of invariants
is exactly `A_i = B^{H_i}` (`Va2_2003.tex` §6.8 / `GST_src/ST.tex` §8.2).

Main declarations:

* `TwoGroupTower.AdjacentQuotient T i hi` (protocol §5) — the quotient group
  `Q_i = H_i / (H_{i+1}).subgroupOf (H_i)`.
* `TwoGroupTower.smul_mem_stage` (protocol §6 / addendum §5.1) — for `g ∈ H_i` and
  `x ∈ B^{H_{i+1}}`, `g • x ∈ B^{H_{i+1}}`; the invariance uses the normality
  `H_{i+1} ◁ H_i` via the identity `h (g x) = g (g⁻¹ h g) x = g x`.
* `TwoGroupTower.restrictedStageAction` (protocol §6) — the `MulSemiringAction`
  of `H_i` on the stage ring `A_{i+1}`.
* `TwoGroupTower.restrictedStageHom` — the same action as a monoid hom to
  `RingAut (A_{i+1})`.
* `TwoGroupTower.subgroupOf_le_ker` (addendum §5.2) — `H_{i+1}` acts trivially on
  `A_{i+1} = B^{H_{i+1}}`, i.e. it lies in the kernel of the restricted action.
* `TwoGroupTower.adjacentQuotientAction` (protocol §7; addendum §5.3) — the
  descended action `Q_i →* RingAut (A_{i+1})`, obtained via
  `QuotientGroup.lift` from the previous kernel fact.
* `TwoGroupTower.adjacentQuotientAction_mk` — compatibility of the descended
  action with the original `H_i`-action after projection.
* `TwoGroupTower.adjacent_isInvariant` (protocol §8; addendum §5.4) — the
  fixed-ring identity `(A_{i+1})^{Q_i} = A_i`, packaged as
  `Algebra.IsInvariant A_i A_{i+1} Q_i` for the algebra structure induced by the
  adjacent inclusion `adjacentHom` and the `Q_i`-action `adjacentQuotientAction`.

Everything is derived; no conclusion is stored as a structure field.
-/

namespace VasiuICM.Verified

namespace TwoGroupTower

variable {B G : Type*} [CommRing B] [Group G] [Finite G] [MulSemiringAction G B]

/-- **The adjacent quotient group** `Q_i = H_i / H_{i+1}` (protocol §5).

Formed from the subgroup `(H_{i+1}).subgroupOf (H_i)` of `H_i`.  As a *type* this
is the set of cosets and needs no normality hypothesis; the group structure (used
downstream) is supplied by the tower's `adjacentQuotient_normal`. -/
abbrev AdjacentQuotient (T : TwoGroupTower B G) (i : ℕ) (_hi : i < T.n) :=
  T.H i ⧸ (T.H (i + 1)).subgroupOf (T.H i)

/-- **`H_i` preserves the stage ring `A_{i+1} = B^{H_{i+1}}`** (protocol §6;
addendum §5.1).

For `g ∈ H_i` and `x ∈ B^{H_{i+1}}`, the translate `g • x` is again fixed by
`H_{i+1}`.  The proof uses the normality `H_{i+1} ◁ H_i` (from `T.H_step`) through
the source identity `h (g x) = g (g⁻¹ h g) x = g x`, where `g⁻¹ h g ∈ H_{i+1}`. -/
theorem smul_mem_stage (T : TwoGroupTower B G) {i : ℕ} (hi : i < T.n)
    (g : T.H i) {x : B} (hx : x ∈ FixedPoints.subring B (T.H (i+1))) :
    (g : G) • x ∈ FixedPoints.subring B (T.H (i+1)) := by
  have hle : T.H (i+1) ≤ T.H i := (T.H_step i hi).1
  have hnorm : ((T.H (i + 1)).subgroupOf (T.H i)).Normal := (T.H_step i hi).2.1
  intro h
  have hconj : ((g : G)⁻¹ * (h : G) * (g : G)) ∈ T.H (i+1) := by
    have hh' : (⟨(h:G), hle h.2⟩ : T.H i) ∈ (T.H (i+1)).subgroupOf (T.H i) := by
      rw [Subgroup.mem_subgroupOf]; exact h.2
    have := hnorm.conj_mem _ hh' g⁻¹
    rw [Subgroup.mem_subgroupOf] at this
    simpa [mul_assoc] using! this
  have hfix : ((g:G)⁻¹ * (h:G) * (g:G)) • x = x := hx ⟨_, hconj⟩
  show (h:G) • ((g:G) • x) = (g:G) • x
  calc (h:G) • ((g:G) • x)
      = ((h:G) * (g:G)) • x := by rw [mul_smul]
    _ = ((g:G) * ((g:G)⁻¹ * (h:G) * (g:G))) • x := by group
    _ = (g:G) • (((g:G)⁻¹ * (h:G) * (g:G)) • x) := by rw [mul_smul]
    _ = (g:G) • x := by rw [hfix]

/-- **The restricted `H_i`-action on the adjacent stage ring** `A_{i+1}`
(protocol §6).

`H_i` acts on `A_{i+1} = B^{H_{i+1}}` by restriction of the `G`-action on `B`;
well-definedness is `smul_mem_stage`.  Recorded as a `MulSemiringAction` (not a
stored field). -/
noncomputable def restrictedStageAction (T : TwoGroupTower B G) {i : ℕ} (hi : i < T.n) :
    MulSemiringAction (T.H i) (StageRing T (i+1)) where
  smul g x := ⟨(g : G) • (x : B), smul_mem_stage T hi g x.2⟩
  one_smul x := by apply Subtype.ext; change (1:G) • (x:B) = _; simp
  mul_smul g g' x := by apply Subtype.ext; exact mul_smul (↑g:G) (↑g':G) (↑x:B)
  smul_zero g := by apply Subtype.ext; change (g:G) • (0:B) = _; simp
  smul_add g x y := by apply Subtype.ext; exact smul_add (↑g:G) (↑x:B) (↑y:B)
  smul_one g := by apply Subtype.ext; change (g:G) • (1:B) = _; simp
  smul_mul g x y := by apply Subtype.ext; exact smul_mul' (↑g:G) (↑x:B) (↑y:B)

/-- **The restricted action as a monoid hom to ring automorphisms**
`H_i →* RingAut (A_{i+1})` (protocol §6). -/
noncomputable def restrictedStageHom (T : TwoGroupTower B G) {i : ℕ} (hi : i < T.n) :
    T.H i →* RingAut (StageRing T (i+1)) :=
  letI := restrictedStageAction T hi
  MulSemiringAction.toRingAut (T.H i) (StageRing T (i+1))

/-- The underlying `B`-value of `restrictedStageHom` is the `G`-translate. -/
theorem restrictedStageHom_apply_coe (T : TwoGroupTower B G) {i : ℕ} (hi : i < T.n)
    (g : T.H i) (x : StageRing T (i+1)) :
    ((restrictedStageHom T hi g x : StageRing T (i+1)) : B) = (g:G) • (x:B) := rfl

/-- **`H_{i+1}` acts trivially on `A_{i+1} = B^{H_{i+1}}`** (addendum §5.2).

Every element of `(H_{i+1}).subgroupOf (H_i)` lies in the kernel of the restricted
action, since points of `B^{H_{i+1}}` are by definition fixed by `H_{i+1}`. -/
theorem subgroupOf_le_ker (T : TwoGroupTower B G) {i : ℕ} (hi : i < T.n) :
    (T.H (i+1)).subgroupOf (T.H i) ≤ (restrictedStageHom T hi).ker := by
  intro n hn
  rw [MonoidHom.mem_ker]; ext x
  show ((restrictedStageHom T hi n x : StageRing T (i+1)) : B) = (x : B)
  rw [restrictedStageHom_apply_coe, Subgroup.mem_subgroupOf] at *
  exact x.2 ⟨(n:G), hn⟩

/-- **The descended adjacent quotient action** `Q_i →* RingAut (A_{i+1})`
(protocol §7; addendum §5.3).

Obtained from the restricted `H_i`-action by the quotient universal property
(`QuotientGroup.lift`), using `subgroupOf_le_ker` (well-definedness).  This is the
actual order-two action of `Q_i = H_i / H_{i+1}` on the adjacent stage ring. -/
noncomputable def adjacentQuotientAction (T : TwoGroupTower B G) {i : ℕ} (hi : i < T.n)
    [hN : ((T.H (i+1)).subgroupOf (T.H i)).Normal] :
    AdjacentQuotient T i hi →* RingAut (StageRing T (i+1)) :=
  QuotientGroup.lift _ (restrictedStageHom T hi) (subgroupOf_le_ker T hi)

/-- **Compatibility of the descended action with the original `H_i`-action**
(protocol §7).

The quotient action precomposed with the projection `H_i → Q_i` recovers the
restricted `H_i`-action. -/
theorem adjacentQuotientAction_mk (T : TwoGroupTower B G) {i : ℕ} (hi : i < T.n)
    [hN : ((T.H (i+1)).subgroupOf (T.H i)).Normal] (g : T.H i) :
    adjacentQuotientAction T hi (QuotientGroup.mk g) = restrictedStageHom T hi g :=
  rfl

/-- **The adjacent fixed-ring identity** `(A_{i+1})^{Q_i} = A_i`
(protocol §8; addendum §5.4).

For the algebra structure on `A_{i+1}` over `A_i` given by the adjacent inclusion
`adjacentHom`, and the `Q_i`-action `adjacentQuotientAction`, the ring `A_i` is
exactly the ring of `Q_i`-invariants of `A_{i+1}`.  Concretely: an element of
`A_{i+1} = B^{H_{i+1}}` fixed by every `Q_i`-coset is fixed by all of `H_i`, hence
lies in `A_i = B^{H_i}` (the reverse inclusion is automatic).  Packaged as
`Algebra.IsInvariant`; not assumed as a structure field. -/
theorem adjacent_isInvariant (T : TwoGroupTower B G) {i : ℕ} (hi : i < T.n)
    [hN : ((T.H (i+1)).subgroupOf (T.H i)).Normal] :
    letI : Algebra (StageRing T i) (StageRing T (i+1)) := (adjacentHom T hi).toAlgebra
    letI : MulSemiringAction (AdjacentQuotient T i hi) (StageRing T (i+1)) :=
      MulSemiringAction.compHom _ (adjacentQuotientAction T hi)
    Algebra.IsInvariant (StageRing T i) (StageRing T (i+1)) (AdjacentQuotient T i hi) := by
  letI : Algebra (StageRing T i) (StageRing T (i+1)) := (adjacentHom T hi).toAlgebra
  letI : MulSemiringAction (AdjacentQuotient T i hi) (StageRing T (i+1)) :=
    MulSemiringAction.compHom _ (adjacentQuotientAction T hi)
  refine ⟨fun b hb => ?_⟩
  have hbA : (b:B) ∈ StageRing T i := by
    intro g
    have h2 : (restrictedStageHom T hi g b : StageRing T (i+1)) = b := hb (QuotientGroup.mk g)
    have h3 : ((restrictedStageHom T hi g b : StageRing T (i+1)) : B) = (b:B) :=
      congrArg Subtype.val h2
    rw [restrictedStageHom_apply_coe] at h3
    exact h3
  exact ⟨⟨(b:B), hbA⟩, rfl⟩

end TwoGroupTower

end VasiuICM.Verified
