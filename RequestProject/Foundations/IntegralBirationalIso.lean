import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# An integral map with the same generic fibre onto a normal base is an isomorphism

The affine heart of "`g₁`, `g₂` are isomorphisms" in the proof of [Va3, 3.4.1]: `g : 𝓜/Hᵢ → 𝓟ᵢ` is
integral, both sides are flat over `O_(v)` with the same generic fibre, and `𝓟ᵢ` is normal.

Affine form: let `A → B` be integral, `s ∈ A` (a uniformizer), `B` without `s`-torsion, `A → A_s`
injective, `A` integrally closed in `A_s`, and `A_s → B_s` bijective. Then `A → B` is bijective.
-/

namespace VasiuICM.IntegralBirational

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]

theorem bijective_algebraMap (s : A)
    (hAinj : Function.Injective (algebraMap A (Localization.Away s)))
    (hBinj : Function.Injective (algebraMap B (Localization.Away (algebraMap A B s))))
    (hclosed : ∀ x : Localization.Away s, IsIntegral A x → ∃ a : A, algebraMap A _ a = x)
    (hiso : Function.Bijective (Localization.awayMap (algebraMap A B) s)) :
    Function.Bijective (algebraMap A B) := by
  set e := Localization.awayMap (algebraMap A B) s
  have hcomm : ∀ a : A, e (algebraMap A _ a) = algebraMap B _ (algebraMap A B a) := fun a =>
    IsLocalization.map_eq _ a
  refine ⟨fun a a' h => hAinj (hiso.1 ?_), fun b => ?_⟩
  · rw [hcomm, hcomm, h]
  · obtain ⟨x, hx⟩ := hiso.2 (algebraMap B _ b)
    have hint : IsIntegral A x := by
      obtain ⟨p, hp, hpb⟩ := Algebra.IsIntegral.isIntegral (R := A) b
      refine ⟨p, hp, hiso.1 ?_⟩
      rw [map_zero]
      have h1 : e (Polynomial.eval₂ (algebraMap A _) x p) =
          Polynomial.eval₂ ((algebraMap B _).comp (algebraMap A B)) (algebraMap B _ b) p := by
        rw [Polynomial.hom_eval₂, hx]
        congr 1
        ext a
        exact hcomm a
      rw [h1, ← Polynomial.hom_eval₂, hpb, map_zero]
    obtain ⟨a, ha⟩ := hclosed x hint
    refine ⟨a, hBinj ?_⟩
    rw [← hcomm, ha, hx]

end VasiuICM.IntegralBirational
