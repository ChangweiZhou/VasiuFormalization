import RequestProject.Verified.LocalizationInvariant
import RequestProject.Verified.StageLocalization
import RequestProject.Verified.AdjacentStageProperties
import Mathlib

/-!
# Localizing the adjacent invariant extension at the selected base prime
(new-prompt §11, tower specialization)

Specialization of the generic localized fixed-ring theorem
`VasiuICM.Verified.isInvariant_localization` to the adjacent stage extension
`A_i ⊆ A_{i+1}` (with the order-two quotient `Q_i` acting, `A_i = A_{i+1}^{Q_i}`),
localized at the multiplicative set `𝔮_i.primeCompl ⊆ A_i` of the section-selected
base prime.

The base localization is the selected local ring `R_i = (A_i)_{𝔮_i}`; the top
localization `SB_i = (𝔮_i.primeCompl)⁻¹ A_{i+1}` is the semilocal ring obtained by
inverting the *base* denominators (it is a product of the `R_{i+1}` factors over
the primes of `A_{i+1}` above `𝔮_i`, but that product decomposition is not needed
here).  The theorem is exactly

```
((𝔮_i.primeCompl)⁻¹ A_{i+1})^{Q_i} = R_i.
```

Main declarations:

* `VasiuICM.Verified.TwoGroupTower.primeCompl_image_le_nonZeroDivisors` — over a
  domain, the image of `𝔮_i.primeCompl` in `A_{i+1}` consists of non-zero-divisors.
* `VasiuICM.Verified.TwoGroupTower.adjacent_selectedLocal_isInvariant` — the
  localized adjacent fixed-ring theorem.
-/

namespace VasiuICM.Verified

namespace TwoGroupTower

open scoped Pointwise

variable {B G : Type*} [CommRing B] [Group G] [Finite G] [MulSemiringAction G B] [IsDomain B]
variable {V : Type*} [CommRing V] [IsLocalRing V]

/-
Over a domain, the image of `𝔮_i.primeCompl ⊆ A_i` under the injective map
`A_i → A_{i+1}` consists of non-zero-divisors of `A_{i+1}`.
-/
theorem primeCompl_image_le_nonZeroDivisors (sec : B →+* V) (T : TwoGroupTower B G) {i : ℕ}
    (hi : i < T.n) :
    letI : Algebra (StageRing T i) (StageRing T (i+1)) := (adjacentHom T hi).toAlgebra
    Algebra.algebraMapSubmonoid (StageRing T (i+1)) (stagePrime sec T i).primeCompl
      ≤ nonZeroDivisors (StageRing T (i+1)) := by
  letI : Algebra (StageRing T i) (StageRing T (i+1)) := (adjacentHom T hi).toAlgebra
  rintro y ⟨x, hx, rfl⟩
  have h_inj : Function.Injective (algebraMap (StageRing T i) (StageRing T (i + 1))) :=
    (faithfulSMul_iff_algebraMap_injective (StageRing T i) (StageRing T (i + 1))).mp
      (adjacent_faithfulSMul T hi)
  have hx0 : x ≠ 0 := fun h => hx (h ▸ Ideal.zero_mem _)
  refine mem_nonZeroDivisors_iff_ne_zero.mpr (fun h => hx0 ?_)
  exact h_inj (by rw [h, map_zero])

/-- **The localized adjacent fixed-ring theorem** (new-prompt §11).

Localizing the adjacent invariant extension `A_i ⊆ A_{i+1}` at the base prime's
multiplicative set `𝔮_i.primeCompl`, the fixed subring of the induced `Q_i`-action
on `(𝔮_i.primeCompl)⁻¹ A_{i+1}` is exactly the selected local ring
`R_i = (A_i)_{𝔮_i}`.  A specialization of `isInvariant_localization`. -/
theorem adjacent_selectedLocal_isInvariant (sec : B →+* V) (T : TwoGroupTower B G) {i : ℕ}
    (hi : i < T.n) [hN : ((T.H (i+1)).subgroupOf (T.H i)).Normal] :
    letI : Algebra (StageRing T i) (StageRing T (i+1)) := (adjacentHom T hi).toAlgebra
    letI : MulSemiringAction (AdjacentQuotient T i hi) (StageRing T (i+1)) :=
      MulSemiringAction.compHom _ (adjacentQuotientAction T hi)
    letI : SMulCommClass (AdjacentQuotient T i hi) (StageRing T i) (StageRing T (i+1)) :=
      adjacentQuotient_smulCommClass T hi
    letI := locMulSemiringAction (StageRing T i) (StageRing T (i+1)) (AdjacentQuotient T i hi)
      ((stagePrime sec T i).primeCompl)
      (Localization (Algebra.algebraMapSubmonoid (StageRing T (i+1))
        (stagePrime sec T i).primeCompl))
    Algebra.IsInvariant (SelectedLocal sec T i)
      (Localization (Algebra.algebraMapSubmonoid (StageRing T (i+1))
        (stagePrime sec T i).primeCompl))
      (AdjacentQuotient T i hi) := by
  letI : Algebra (StageRing T i) (StageRing T (i+1)) := (adjacentHom T hi).toAlgebra
  letI : MulSemiringAction (AdjacentQuotient T i hi) (StageRing T (i+1)) :=
    MulSemiringAction.compHom _ (adjacentQuotientAction T hi)
  letI : SMulCommClass (AdjacentQuotient T i hi) (StageRing T i) (StageRing T (i+1)) :=
    adjacentQuotient_smulCommClass T hi
  haveI : Algebra.IsInvariant (StageRing T i) (StageRing T (i+1)) (AdjacentQuotient T i hi) :=
    adjacent_isInvariant T hi
  haveI : Finite (AdjacentQuotient T i hi) := inferInstance
  exact isInvariant_localization (StageRing T i) (StageRing T (i+1)) (AdjacentQuotient T i hi)
    ((stagePrime sec T i).primeCompl) (SelectedLocal sec T i)
    (Localization (Algebra.algebraMapSubmonoid (StageRing T (i+1))
      (stagePrime sec T i).primeCompl))
    (primeCompl_image_le_nonZeroDivisors sec T hi)

/-- **The finite base-changed adjacent algebra** `C_{i+1} = R_i ⊗_{A_i} A_{i+1}`
(new-prompt §6), realized as the localization of `A_{i+1}` at the *base*
multiplicative set `𝔮_i.primeCompl ⊆ A_i`.

This is the finite object over `R_i`: it is a product of the local factors over
the primes of `A_{i+1}` above `𝔮_i`, and is finite over `R_i` (unlike the
localization of `A_{i+1}` at a single upper prime `𝔮_{i+1}`, which need not be
finite over `R_i`). -/
abbrev AdjacentBaseChange (sec : B →+* V) (T : TwoGroupTower B G) {i : ℕ} (hi : i < T.n) :
    Type _ :=
  letI : Algebra (StageRing T i) (StageRing T (i+1)) := (adjacentHom T hi).toAlgebra
  Localization (Algebra.algebraMapSubmonoid (StageRing T (i+1)) (stagePrime sec T i).primeCompl)

set_option synthInstance.maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
omit [IsDomain B] in
/-- **The finite base-changed algebra is module-finite over the base local ring**
`Module.Finite R_i C_{i+1}` (new-prompt §6).

Localization of the module-finite adjacent extension `A_i → A_{i+1}`
(`adjacent_moduleFinite`) at the base prime `𝔮_i`, via `Module.Finite.of_isLocalization`.
Requires the same finiteness inputs as `adjacent_moduleFinite`: `A_0` Noetherian and
`B` module-finite over `A_0`. -/
theorem adjacentBaseChange_moduleFinite (sec : B →+* V) (T : TwoGroupTower B G) {i : ℕ}
    (hi : i < T.n) [IsNoetherianRing (StageRing T 0)] [Module.Finite (StageRing T 0) B] :
    letI : Algebra (StageRing T i) (StageRing T (i+1)) := (adjacentHom T hi).toAlgebra
    Module.Finite (SelectedLocal sec T i) (AdjacentBaseChange sec T hi) := by
  letI : Algebra (StageRing T i) (StageRing T (i+1)) := (adjacentHom T hi).toAlgebra
  haveI : Module.Finite (StageRing T i) (StageRing T (i+1)) := adjacent_moduleFinite T hi
  exact Module.Finite.of_isLocalization (StageRing T i) (StageRing T (i+1))
    (Rₚ := SelectedLocal sec T i) (Sₚ := AdjacentBaseChange sec T hi)
    (stagePrime sec T i).primeCompl

/-- **The section extends to the finite base-changed algebra** `C_{i+1} → V`
(new-prompt §6).

The stage section `s_{i+1} : A_{i+1} → V` lifts to `C_{i+1} = (𝔮_i.primeCompl)⁻¹ A_{i+1}`,
because every base denominator `x ∈ 𝔮_i.primeCompl ⊆ A_i` maps (through
`s_{i+1} ∘ adjacentHom = s_i`) to an element outside `𝔪_V`, hence to a unit of the
local ring `V`. -/
noncomputable def adjacentBaseChangeSection (sec : B →+* V) (T : TwoGroupTower B G) {i : ℕ}
    (hi : i < T.n) : AdjacentBaseChange sec T hi →+* V :=
  letI : Algebra (StageRing T i) (StageRing T (i+1)) := (adjacentHom T hi).toAlgebra
  IsLocalization.lift
    (M := Algebra.algebraMapSubmonoid (StageRing T (i+1)) (stagePrime sec T i).primeCompl)
    (g := stageSection sec T (i+1))
    (by
      rintro ⟨_, x, hx, rfl⟩
      rw [← IsLocalRing.notMem_maximalIdeal]
      show stageSection sec T (i + 1) (adjacentHom T hi x) ∉ _
      rw [stageSection_adjacentHom_apply]
      intro hmem
      exact hx (Ideal.mem_comap.mpr hmem))

omit [IsDomain B] in
@[simp]
theorem adjacentBaseChangeSection_mk (sec : B →+* V) (T : TwoGroupTower B G) {i : ℕ}
    (hi : i < T.n) (x : StageRing T (i+1)) :
    adjacentBaseChangeSection sec T hi (algebraMap _ _ x) = stageSection sec T (i+1) x := by
  unfold adjacentBaseChangeSection
  rw [IsLocalization.lift_eq]

end TwoGroupTower

end VasiuICM.Verified