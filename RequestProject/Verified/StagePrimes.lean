import RequestProject.Verified.StageFractionField
import Mathlib

/-!
# Section-selected primes of the stage tower (new-prompt §8)

Given a global section `sec : B →+* V` into a local ring `V` (the DVR of the
selection), each stage ring `A_i = B^{H_i}` carries the *selected prime*
`𝔮_i = s_i⁻¹(𝔪_V)`, the contraction of the maximal ideal of `V` along the stage
section `s_i = sec|_{A_i}`.

Main declarations:

* `TwoGroupTower.stagePrime` (new-prompt §8) — `𝔮_i = comap (stageSection sec i)
  𝔪_V`.
* `TwoGroupTower.stagePrime_isPrime` — each `𝔮_i` is prime.
* `TwoGroupTower.stagePrime_comap_adjacent` — `𝔮_{i+1} ∩ A_i = 𝔮_i`
  (compatibility along the adjacent inclusion).
* `TwoGroupTower.stagePrime_last` — the top selected prime is the contraction of
  `sec⁻¹(𝔪_V)` under the endpoint equivalence `A_n ≃ B`.

The section determines the primes; they are not arbitrary data.
-/

namespace VasiuICM.Verified

namespace TwoGroupTower

variable {B G : Type*} [CommRing B] [Group G] [Finite G] [MulSemiringAction G B]
variable {V : Type*} [CommRing V] [IsLocalRing V]

/-- **The section-selected prime of the `i`-th stage** `𝔮_i = s_i⁻¹(𝔪_V)`
(new-prompt §8).

The contraction of the maximal ideal of the local ring `V` along the stage
section `s_i = sec|_{A_i}`. -/
def stagePrime (sec : B →+* V) (T : TwoGroupTower B G) (i : ℕ) : Ideal (StageRing T i) :=
  Ideal.comap (stageSection sec T i) (IsLocalRing.maximalIdeal V)

/-- **Each selected prime is prime** (new-prompt §8).

`𝔮_i` is the contraction of the (prime) maximal ideal `𝔪_V`, hence prime. -/
instance stagePrime_isPrime (sec : B →+* V) (T : TwoGroupTower B G) (i : ℕ) :
    (stagePrime sec T i).IsPrime :=
  Ideal.IsPrime.comap _

/-- **Compatibility of selected primes along adjacent stages** `𝔮_{i+1} ∩ A_i = 𝔮_i`
(new-prompt §8).

Contracting `𝔮_{i+1}` along the adjacent inclusion `A_i → A_{i+1}` recovers `𝔮_i`,
because the stage sections are compatible (`s_{i+1}|_{A_i} = s_i`). -/
theorem stagePrime_comap_adjacent (sec : B →+* V) (T : TwoGroupTower B G) {i : ℕ}
    (hi : i < T.n) :
    Ideal.comap (adjacentHom T hi) (stagePrime sec T (i + 1)) = stagePrime sec T i := by
  unfold stagePrime
  rw [Ideal.comap_comap, stageSection_comp_adjacentHom]

/-- **The top selected prime** (new-prompt §8).

Under the endpoint equivalence `A_n ≃+* B`, the top selected prime `𝔮_n` is the
contraction of the global prime `sec⁻¹(𝔪_V)` of `B`. -/
theorem stagePrime_last (sec : B →+* V) (T : TwoGroupTower B G) :
    stagePrime sec T T.n
      = Ideal.comap (lastEquiv T : StageRing T T.n →+* B)
          (Ideal.comap sec (IsLocalRing.maximalIdeal V)) := by
  unfold stagePrime
  rw [Ideal.comap_comap]
  rfl

end TwoGroupTower

end VasiuICM.Verified
