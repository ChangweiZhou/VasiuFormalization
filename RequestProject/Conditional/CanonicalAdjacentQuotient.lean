import RequestProject.Verified.AdjacentQuotientAlgAction

/-!
# The padded canonical adjacent quotient family (new-prompt Round: Prompt 3, §1–§2)

The eventual raw two-group system needs an adjacent quotient group for every
`i : ℕ`, but the honest global adjacent quotient `T.AdjacentQuotient i hi` only
exists for `hi : i < T.n`.  Matching the padded stage index (Issue B), we pad the
quotient family: it is the honest quotient in range and `PUnit` after the last
stage — **not** `Fin 2`.

* `CanonicalAdjacentQuotient T i` — the padded quotient type.
* `canonicalAdjacentGroup`, `canonicalAdjacentFintype` — its group and finite
  structures, by cases on `i < T.n` (the honest quotient uses
  `T.adjacentQuotient_normal`; `PUnit` its own instances).
* `canonicalAdjacentCardTwo` — in range the quotient has order `2`, reduced to
  `T.adjacentQuotient_card_eq_two`.

No action after the end of the tower is invented; the padded slots are `PUnit`.
-/

namespace VasiuICM.Conditional

open VasiuICM.Verified

variable {B G : Type*} [CommRing B] [Group G] [Finite G] [MulSemiringAction G B]

/-- **The padded adjacent quotient type** (Prompt 3, §1).

`T.AdjacentQuotient i hi` in range, `PUnit` after the last stage.  The honest
quotient type does not depend on the proof `hi`, so this is well defined by
`dite` on `i < T.n`.  We do **not** use `Fin 2` as a replacement for the actual
quotient. -/
def CanonicalAdjacentQuotient (T : TwoGroupTower B G) (i : ℕ) : Type _ :=
  if hi : i < T.n then TwoGroupTower.AdjacentQuotient T i hi else PUnit

/-- **Group structure on the padded adjacent quotient** (Prompt 3, §1), by cases:
the honest quotient's group structure (from `T.adjacentQuotient_normal`) in range,
`PUnit`'s trivial group after the end. -/
noncomputable instance canonicalAdjacentGroup (T : TwoGroupTower B G) (i : ℕ) :
    Group (CanonicalAdjacentQuotient T i) := by
  unfold CanonicalAdjacentQuotient
  by_cases hi : i < T.n
  · rw [dif_pos hi]; letI := T.adjacentQuotient_normal hi; infer_instance
  · rw [dif_neg hi]; infer_instance

/-- **Finite structure on the padded adjacent quotient** (Prompt 3, §1). -/
noncomputable instance canonicalAdjacentFintype (T : TwoGroupTower B G) (i : ℕ) :
    Fintype (CanonicalAdjacentQuotient T i) := by
  unfold CanonicalAdjacentQuotient
  by_cases hi : i < T.n
  · rw [dif_pos hi]
    haveI : Finite (TwoGroupTower.AdjacentQuotient T i hi) := inferInstance
    exact Fintype.ofFinite _
  · rw [dif_neg hi]; infer_instance

/-- **The in-range adjacent quotient has order two** (Prompt 3, §2).

Reduced to the verified global fact `T.adjacentQuotient_card_eq_two`. -/
theorem canonicalAdjacentCardTwo (T : TwoGroupTower B G) (i : ℕ) (hi : i < T.n) :
    Fintype.card (CanonicalAdjacentQuotient T i) = 2 := by
  rw [← Nat.card_eq_fintype_card]
  rw [congrArg Nat.card (show CanonicalAdjacentQuotient T i
      = TwoGroupTower.AdjacentQuotient T i hi by
        unfold CanonicalAdjacentQuotient; rw [dif_pos hi])]
  exact T.adjacentQuotient_card_eq_two hi

/-- **Transport of a group along a carrier equality to a multiplicative
equivalence.**  If `α = β` as types and the two group structures agree over that
identification (`HEq`), then the carrier cast is a `MulEquiv`.  Used to package
the `dif_pos` identification of the padded and honest adjacent quotients. -/
def mulEquivOfGroupHEq {α β : Type u} (h : α = β) (ga : Group α) (gb : Group β)
    (hg : HEq ga gb) : @MulEquiv α β ga.toMul gb.toMul := by
  cases h; cases hg; exact MulEquiv.refl _

/-- **The in-range canonical/honest adjacent-quotient equivalence** (Prompt 2, §2).

For `hi : i < T.n` the padded quotient `CanonicalAdjacentQuotient T i` is, by
`dif_pos hi`, definitionally the honest quotient `T.AdjacentQuotient i hi`.  This
multiplicative equivalence packages that identification (with the honest
quotient's group structure supplied by `T.adjacentQuotient_normal hi`), so that
downstream declarations phrased over the honest quotient can be transported to
the padded family without rewriting through `dif_pos` by hand. -/
noncomputable def canonicalAdjacentQuotientEquiv (T : TwoGroupTower B G) (i : ℕ)
    (hi : i < T.n) :
    letI := T.adjacentQuotient_normal hi
    CanonicalAdjacentQuotient T i ≃* TwoGroupTower.AdjacentQuotient T i hi := by
  letI := T.adjacentQuotient_normal hi
  have h : CanonicalAdjacentQuotient T i = TwoGroupTower.AdjacentQuotient T i hi := dif_pos hi
  have hg : HEq (canonicalAdjacentGroup T i)
      (inferInstance : Group (TwoGroupTower.AdjacentQuotient T i hi)) := by
    unfold canonicalAdjacentGroup
    simp only [hi, dif_pos, id]
    exact cast_heq _ _
  exact mulEquivOfGroupHEq h (canonicalAdjacentGroup T i) _ hg

end VasiuICM.Conditional
