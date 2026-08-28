import RequestProject.Verified.StageLocalization
import Mathlib

/-!
# The decomposition subgroup of the selected prime (new-prompt §10)

The order-two quotient `Q_i` acts on the ideals of `A_{i+1}` (pointwise, via
`adjacentQuotientAction`).  The *decomposition subgroup* of the selected prime
`𝔮_{i+1}` is its stabilizer

```
D_i = Stab_{Q_i}(𝔮_{i+1}).
```

Main declarations:

* `TwoGroupTower.decompositionSubgroup` (new-prompt §10) — `D_i` as a subgroup of
  `Q_i`.
* `TwoGroupTower.decompositionSubgroup_card` (new-prompt §10) — `|D_i| ∈ {1, 2}`
  (a subgroup of the order-two group `Q_i`).

The full local dichotomy (`D_i = 1` split/étale factor vs. `D_i = Q_i` quadratic
selected extension) requires the standard decomposition of a *localized finite
Galois algebra* into factors; that decomposition is the narrowest external input
still missing and is recorded in the status notes rather than assumed here.
-/

namespace VasiuICM.Verified

namespace TwoGroupTower

open scoped Pointwise

variable {B G : Type*} [CommRing B] [Group G] [Finite G] [MulSemiringAction G B]
variable {V : Type*} [CommRing V] [IsLocalRing V]

set_option synthInstance.maxHeartbeats 1000000 in
/-- **The decomposition subgroup** `D_i = Stab_{Q_i}(𝔮_{i+1})` (new-prompt §10).

`Q_i` acts on the ideals of `A_{i+1}` via the quotient action; `D_i` is the
stabilizer of the selected prime `𝔮_{i+1}`. -/
noncomputable def decompositionSubgroup (sec : B →+* V) (T : TwoGroupTower B G) {i : ℕ}
    (hi : i < T.n) [hN : ((T.H (i+1)).subgroupOf (T.H i)).Normal] :
    Subgroup (AdjacentQuotient T i hi) :=
  letI : MulSemiringAction (AdjacentQuotient T i hi) (StageRing T (i+1)) :=
    MulSemiringAction.compHom _ (adjacentQuotientAction T hi)
  letI : MulSemiringAction (AdjacentQuotient T i hi) (Ideal (StageRing T (i+1))) :=
    Ideal.pointwiseMulSemiringAction
  MulAction.stabilizer (AdjacentQuotient T i hi) (stagePrime sec T (i + 1))

/-- **The decomposition subgroup has order `1` or `2`** (new-prompt §10).

`D_i` is a subgroup of the order-two group `Q_i`, so `|D_i|` divides `2`. -/
theorem decompositionSubgroup_card (sec : B →+* V) (T : TwoGroupTower B G) {i : ℕ}
    (hi : i < T.n) [hN : ((T.H (i+1)).subgroupOf (T.H i)).Normal] :
    Nat.card (decompositionSubgroup sec T hi) = 1 ∨
      Nat.card (decompositionSubgroup sec T hi) = 2 := by
  have hdvd : Nat.card (decompositionSubgroup sec T hi) ∣ Nat.card (AdjacentQuotient T i hi) :=
    Subgroup.card_subgroup_dvd_card _
  rw [adjacentQuotient_card_eq_two T hi] at hdvd
  exact (Nat.dvd_prime Nat.prime_two).mp hdvd

end TwoGroupTower

end VasiuICM.Verified
