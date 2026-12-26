import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# Invariants commute with localization at an invariant element

Let `φ i` be ring endomorphisms of `B` and `ψ i` of `C`, with `ℓ : B → C` a localization at `r`,
`ℓ ∘ φ i = ψ i ∘ ℓ` and `φ i r = r`. If every element of `B` has finitely many images under the
`φ i` (open stabilisers in a compact group), then every `ψ`-invariant element of `C` is, up to a
power of `ℓ r`, the image of a `φ`-invariant element of `B`. This is the localisation condition for
gluing the invariant subrings into a relative spectrum (the quotient of a scheme by a profinite
group acting through finite quotients on sections).
-/

namespace VasiuICM.InvariantLocalization

variable {ι B C : Type*} [CommRing B] [CommRing C] (φ : ι → B →+* B) (ψ : ι → C →+* C)
  (ℓ : B →+* C) (r : B)

/-- **Invariant elements of the localization.** -/
theorem exists_invariant_of_invariant (hloc : ∀ c : C, ∃ (b : B) (n : ℕ), c * ℓ r ^ n = ℓ b)
    (heq : ∀ x y : B, ℓ x = ℓ y → ∃ m : ℕ, r ^ m * x = r ^ m * y)
    (hcomm : ∀ i b, ℓ (φ i b) = ψ i (ℓ b)) (hr : ∀ i, φ i r = r)
    (hfin : ∀ b : B, (Set.range fun i => φ i b).Finite)
    (c : C) (hc : ∀ i, ψ i c = c) :
    ∃ (b : B) (n : ℕ), (∀ i, φ i b = b) ∧ c * ℓ r ^ n = ℓ b := by
  obtain ⟨b₀, n, hb₀⟩ := hloc c
  -- for every `i`, `φ i b₀` and `b₀` agree in `C`
  have hagree : ∀ i, ℓ (φ i b₀) = ℓ b₀ := by
    intro i
    have h1 : ψ i (c * ℓ r ^ n) = ψ i (ℓ b₀) := by rw [hb₀]
    rw [map_mul, map_pow, hc i, ← hcomm i r, hr i, hb₀, ← hcomm i b₀] at h1
    exact h1.symm
  -- a uniform power of `r` kills all the differences, by finiteness of the orbit
  have hm : ∀ y ∈ Set.range (fun i => φ i b₀), ∃ m : ℕ, r ^ m * y = r ^ m * b₀ := by
    rintro _ ⟨i, rfl⟩
    exact heq _ _ (hagree i)
  choose! m hm using hm
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ y ∈ Set.range (fun i => φ i b₀), m y ≤ M :=
    ((hfin b₀).image m).bddAbove.imp fun M hM y hy => hM ⟨y, hy, rfl⟩
  have hkill : ∀ i, r ^ M * φ i b₀ = r ^ M * b₀ := by
    intro i
    have hy : φ i b₀ ∈ Set.range (fun i => φ i b₀) := ⟨i, rfl⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hM _ hy)
    rw [hk, pow_add, mul_comm (r ^ m _) (r ^ k), mul_assoc, mul_assoc, hm _ hy]
  refine ⟨r ^ M * b₀, n + M, fun i => ?_, ?_⟩
  · rw [map_mul, map_pow, hr i, hkill i]
  · rw [map_mul, map_pow, ← hb₀, pow_add]; ring

end VasiuICM.InvariantLocalization
