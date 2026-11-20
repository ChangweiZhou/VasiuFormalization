import RequestProject.External.FLT.Artin.CompatPlaces
import RequestProject.External.FLT.Artin.Definitions.Def_NumberField_PlaceTransport
import RequestProject.External.FLT.P2MUtil

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `P2M/Sol/S_NumberField_PlaceTransport_orbit_eq_setOf_under_eq.lean` (source SHA-256 `faa9c63b6cc00da97a6c5c5e27b6b6a7289fa8e9f16b4fcc449ff49c1ad64f79`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
namespace P2MW.S_NumberField_PlaceTransport_orbit_eq_setOf_under_eq

set_option autoImplicit false
open scoped NumberField.PlaceTransport
open scoped Pointwise

namespace P2mS26A2

open IsDedekindDomain NumberField

theorem numberField_of_algebra (E K : Type*) [Field E] [Field K] [NumberField K] [Algebra E K] : NumberField E := by
  haveI : CharZero E := RingHom.charZero (algebraMap E K)
  exact { to_charZero := inferInstance,
          to_finiteDimensional :=
            FiniteDimensional.of_injective (algebraMap E K).toRatAlgHom.toLinearMap (algebraMap E K).injective }

theorem smul_asIdeal_eq (E K : Type*) [Field E] [Field K] [Algebra E K] (σ : K ≃ₐ[E] K) (w : HeightOneSpectrum (𝓞 K)) :
    (σ • w).asIdeal = σ • w.asIdeal := by
  ext x
  rw [NumberField.PlaceTransport.mem_smul_asIdeal_iff, Ideal.mem_pointwise_smul_iff_inv_smul_mem]

end P2mS26A2

open IsDedekindDomain NumberField in
theorem solution (E K : Type*) [Field E] [Field K] [NumberField K]
    [Algebra E K] [IsGalois E K] (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    MulAction.orbit (K ≃ₐ[E] K) w =
      {w' | w'.under (NumberField.RingOfIntegers E) = w.under (NumberField.RingOfIntegers E)} := by
  classical
  haveI : NumberField E := P2mS26A2.numberField_of_algebra E K
  haveI : w.asIdeal.IsPrime := w.isPrime
  haveI : w.asIdeal.LiesOver (w.under (𝓞 E)).asIdeal := ⟨rfl⟩
  have horb := Algebra.IsInvariant.orbit_eq_primesOver (𝓞 E) (𝓞 K) (K ≃ₐ[E] K) (w.under (𝓞 E)).asIdeal w.asIdeal
  ext w'
  constructor
  · rintro ⟨σ, rfl⟩
    apply HeightOneSpectrum.ext
    change Ideal.under (𝓞 E) (σ • w).asIdeal = Ideal.under (𝓞 E) w.asIdeal
    rw [P2mS26A2.smul_asIdeal_eq, Ideal.under_smul]
  · intro hw'
    have hmem : w'.asIdeal ∈ (w.under (𝓞 E)).asIdeal.primesOver (𝓞 K) :=
      ⟨w'.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal hw').symm⟩⟩
    rw [← horb] at hmem
    obtain ⟨σ, hσ⟩ := hmem
    refine ⟨σ, HeightOneSpectrum.ext ?_⟩
    change (σ • w).asIdeal = w'.asIdeal
    rw [P2mS26A2.smul_asIdeal_eq]
    exact hσ
