import RequestProject.Verified.StagePrimes
import Mathlib

/-!
# The selected local tower (new-prompt §9)

Localizing each stage `A_i` at its section-selected prime `𝔮_i` produces the
selected local ring `R_i = (A_i)_{𝔮_i}`.  The adjacent inclusions and the stage
sections localize compatibly.

Main declarations:

* `TwoGroupTower.SelectedLocal` — `R_i = (A_i)_{𝔮_i} = Localization.AtPrime 𝔮_i`.
* `TwoGroupTower.localizedAdjacentHom` (new-prompt §9) — `R_i →+* R_{i+1}`, the
  localization of `adjacentHom` (well-defined by `stagePrime_comap_adjacent`).
* `TwoGroupTower.localizedStageSection` (new-prompt §9) — `R_i →+* V`, the
  localization of the stage section; every denominator (element outside `𝔮_i`)
  maps to a unit of the local ring `V`.
* `TwoGroupTower.localizedStageSection_comp` — compatibility of the localized
  sections at adjacent stages.
-/

namespace VasiuICM.Verified

namespace TwoGroupTower

variable {B G : Type*} [CommRing B] [Group G] [Finite G] [MulSemiringAction G B]
variable {V : Type*} [CommRing V] [IsLocalRing V]

/-- **The selected local ring** `R_i = (A_i)_{𝔮_i}` (new-prompt §9). -/
abbrev SelectedLocal (sec : B →+* V) (T : TwoGroupTower B G) (i : ℕ) : Type _ :=
  Localization.AtPrime (stagePrime sec T i)

/-- **The localized adjacent map** `R_i →+* R_{i+1}` (new-prompt §9).

The localization of `adjacentHom` at the selected primes, well-defined because
`𝔮_i = 𝔮_{i+1} ∩ A_i` (`stagePrime_comap_adjacent`). -/
noncomputable def localizedAdjacentHom (sec : B →+* V) (T : TwoGroupTower B G) {i : ℕ}
    (hi : i < T.n) : SelectedLocal sec T i →+* SelectedLocal sec T (i + 1) :=
  Localization.localRingHom (stagePrime sec T i) (stagePrime sec T (i + 1)) (adjacentHom T hi)
    (stagePrime_comap_adjacent sec T hi).symm

/-- **The localized stage section** `R_i →+* V` (new-prompt §9).

The stage section `s_i : A_i → V` extends to the localization because every
element outside `𝔮_i = s_i⁻¹(𝔪_V)` maps to a unit of the local ring `V`. -/
noncomputable def localizedStageSection (sec : B →+* V) (T : TwoGroupTower B G) (i : ℕ) :
    SelectedLocal sec T i →+* V :=
  IsLocalization.lift (M := (stagePrime sec T i).primeCompl)
    (g := stageSection sec T i)
    (fun y => by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hmem
      exact y.2 (Ideal.mem_comap.mpr hmem))

@[simp]
theorem localizedStageSection_mk (sec : B →+* V) (T : TwoGroupTower B G) (i : ℕ)
    (x : StageRing T i) :
    localizedStageSection sec T i (algebraMap _ _ x) = stageSection sec T i x := by
  unfold localizedStageSection
  rw [IsLocalization.lift_eq]

/-- **Compatibility of localized sections at adjacent stages** (new-prompt §9).

`s^loc_{i+1} ∘ (R_i → R_{i+1}) = s^loc_i`: localizing the compatibility
`s_{i+1}|_{A_i} = s_i` of the stage sections. -/
theorem localizedStageSection_comp (sec : B →+* V) (T : TwoGroupTower B G) {i : ℕ}
    (hi : i < T.n) :
    (localizedStageSection sec T (i + 1)).comp (localizedAdjacentHom sec T hi)
      = localizedStageSection sec T i := by
  apply IsLocalization.ringHom_ext (stagePrime sec T i).primeCompl
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply]
  rw [localizedAdjacentHom, Localization.localRingHom_to_map, localizedStageSection_mk,
    localizedStageSection_mk, stageSection_adjacentHom_apply]

end TwoGroupTower

end VasiuICM.Verified
