import RequestProject.Vasiu.PrincipalAugmentationTaylor
import Mathlib.RingTheory.Filtration

/-! # Separatedness of the actual Taylor expansion

Vanishing of all coefficients forces membership in every power of the actual
augmentation ideal. Local Krull intersection then proves injectivity, with
no completeness or assumed embedding into a formal ring.
-/

noncomputable section
open nonZeroDivisors

namespace VasiuICM

variable {B C : Type*} [CommRing B] [CommRing C] [Algebra B C]
  (σ : C →ₐ[B] B) {t : C}
  (ht : t ∈ nonZeroDivisors C)
  (hI : RingHom.ker σ.toRingHom = Ideal.span {t})

theorem principalAugmentationTaylor_mem_pow_of_coeff_zero (n : ℕ) (x : C)
    (hx : ∀ i, principalAugmentationTaylorCoefficient σ ht hI i x = 0) :
    x ∈ RingHom.ker σ.toRingHom ^ n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
      have hσ : σ x = 0 := hx 0
      have hD : ∀ i, principalAugmentationTaylorCoefficient σ ht hI i
          (principalAugmentationDividedRemainder σ ht hI x) = 0 :=
        fun i => hx (i + 1)
      have hspec := principalAugmentationDividedRemainder_spec σ ht hI x
      rw [hσ, map_zero, zero_add] at hspec
      rw [← hspec, pow_succ']
      apply Ideal.mul_mem_mul
      · rw [hI]
        exact Ideal.mem_span_singleton_self t
      · exact ih _ hD

theorem principalAugmentationTaylor_eq_zero_of_coeff_zero
    [Nontrivial B] [IsNoetherianRing C] [IsLocalRing C] (x : C)
    (hx : ∀ i, principalAugmentationTaylorCoefficient σ ht hI i x = 0) : x = 0 := by
  have hmem : x ∈ (⨅ n : ℕ, RingHom.ker σ.toRingHom ^ n) :=
    Ideal.mem_iInf.mpr (fun n => principalAugmentationTaylor_mem_pow_of_coeff_zero σ ht hI n x hx)
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (RingHom.ker_ne_top σ.toRingHom)] at hmem
  exact Ideal.mem_bot.mp hmem

/-- The literal Taylor map embeds the original Noetherian local augmented ring. -/
theorem principalAugmentationTaylor_injective
    [Nontrivial B] [IsNoetherianRing C] [IsLocalRing C] :
    Function.Injective (principalAugmentationTaylor σ ht hI) := by
  intro x y hxy
  apply sub_eq_zero.mp
  apply principalAugmentationTaylor_eq_zero_of_coeff_zero σ ht hI
  intro n
  have hzero : principalAugmentationTaylor σ ht hI (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have h := congrArg (PowerSeries.coeff n) hzero
  simpa only [principalAugmentationTaylor_coeff, map_zero] using! h

/-- The actual regular parameter has formal expansion X. -/
theorem principalAugmentationTaylor_parameter :
    principalAugmentationTaylor σ ht hI t = PowerSeries.X := by
  ext n
  rw [principalAugmentationTaylor_coeff, PowerSeries.coeff_X]
  cases n with
  | zero =>
      change σ t = if 0 = 1 then 1 else 0
      simp only [zero_ne_one, ↓reduceIte]
      change t ∈ RingHom.ker σ.toRingHom
      rw [hI]
      exact Ideal.mem_span_singleton_self t
  | succ n =>
      rw [principalAugmentationTaylorCoefficient_succ]
      have hD : principalAugmentationDividedRemainder σ ht hI t = 1 := by
        simpa only [mul_one] using! principalAugmentationDividedRemainder_parameter_mul σ ht hI (1 : C)
      rw [hD]
      have h := principalAugmentationTaylorCoefficient_constant σ ht hI n (1 : B)
      simpa only [map_one, Nat.add_eq_right] using! h

end VasiuICM

#print axioms VasiuICM.principalAugmentationTaylor_injective
#print axioms VasiuICM.principalAugmentationTaylor_parameter
