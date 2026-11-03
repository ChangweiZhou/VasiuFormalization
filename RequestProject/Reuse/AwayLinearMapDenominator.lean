import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.RingTheory.Localization.Away.Basic

namespace VasiuICM

/-- One common power clears a finite family of coordinates of a map from a finitely
presented module. The numerator is a linear map, not pointwise chosen numerators. -/
theorem away_linearMap_common_denominator
    {A P : Type*} [CommRing A] [AddCommGroup P] [Module A P]
    [Module.FinitePresentation A P] (t : A) (n : ℕ)
    (g : P →ₗ[A] (Fin n → Localization.Away t)) :
    ∃ (N : ℕ) (h : P →ₗ[A] (Fin n → A)),
      ∀ z j, algebraMap A (Localization.Away t) (h z j) =
        algebraMap A (Localization.Away t) (t ^ N) * g z j := by
  classical
  let S := Submonoid.powers t
  have hc (j : Fin n) :=
    Module.FinitePresentation.exists_lift_of_isLocalizedModule S
      (Algebra.linearMap A (Localization.Away t)) ((LinearMap.proj j).comp g)
  choose h s hs using hc
  let b : S := ∏ j : Fin n, s j
  obtain ⟨N, hN⟩ := b.property
  refine ⟨N, LinearMap.pi (fun j => (↑(∏ k ∈ Finset.univ.erase j, s k) : A) • h j), ?_⟩
  intro z j
  have hj := congrArg (fun f : P →ₗ[A] Localization.Away t => f z) (hs j)
  have hb : (∏ k ∈ Finset.univ.erase j, s k) * s j = b :=
    Finset.prod_erase_mul _ _ (Finset.mem_univ j)
  change algebraMap A (Localization.Away t)
    ((↑(∏ k ∈ Finset.univ.erase j, s k) : A) • h j z) = _
  change algebraMap A (Localization.Away t) (h j z) =
    (s j : A) • g z j at hj
  simp only [smul_eq_mul, map_mul, hj, Algebra.smul_def]
  rw [← mul_assoc, ← map_mul]
  have hb' := congrArg (fun a : S => (a : A)) hb
  change (↑(∏ k ∈ Finset.univ.erase j, s k) : A) * ↑(s j) = ↑b at hb'
  rw [hb', ← hN]

end VasiuICM

#print axioms VasiuICM.away_linearMap_common_denominator
