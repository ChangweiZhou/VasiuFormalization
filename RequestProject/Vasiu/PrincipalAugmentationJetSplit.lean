import RequestProject.Vasiu.RegularPrincipalPowerLayers

/-! # Splitting off the constant term of an infinitesimal jet

For a regular principal split augmentation, the actual constant-term section
and multiplication by the regular parameter identify `B × C / I ^ n` with
`C / I ^ (n + 1)`. No freeness or chosen module splitting is assumed.
-/

noncomputable section
open nonZeroDivisors

namespace VasiuICM

variable {C : Type*} [CommRing C]

/-- Multiplication by the regular parameter identifies the previous jet
quotient with the image of the augmentation ideal in the next quotient. -/
def regularPrincipalJetMulEquiv (I : Ideal C) {t : C}
    (ht : t ∈ nonZeroDivisors C) (hI : I = Ideal.span {t}) (n : ℕ) :
    (C ⧸ I ^ n) ≃ₗ[C] ↥(Submodule.map (I ^ (n + 1)).mkQ I) := by
  have hcolon : I ^ n = (I ^ (n + 1)).colon {t} := by
    rw [pow_succ', hI, AnthropicDivisorSum.colon_span_singleton_mul ht]
  exact (Submodule.quotEquivOfEq _ _ hcolon).trans
    ((AnthropicDivisorSum.quotColonEquivMapSpan (I ^ (n + 1)) t).trans
      (LinearEquiv.ofEq _ _
        (congrArg (fun J : Ideal C => Submodule.map (I ^ (n + 1)).mkQ J) hI.symm)))

theorem regularPrincipalJetMulEquiv_apply_mk (I : Ideal C) {t : C}
    (ht : t ∈ nonZeroDivisors C) (hI : I = Ideal.span {t}) (n : ℕ) (x : C) :
    (regularPrincipalJetMulEquiv I ht hI n (Ideal.Quotient.mk (I ^ n) x) :
        C ⧸ I ^ (n + 1)) = Ideal.Quotient.mk (I ^ (n + 1)) (x * t) := by
  rfl

variable {B : Type*} [CommRing B] [Algebra B C] (σ : C →ₐ[B] B) {t : C}

/-- Add a base coefficient to the parameter times a shorter jet. -/
def principalAugmentationJetStepMap
    (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) (n : ℕ) :
    (B × (C ⧸ (RingHom.ker σ.toRingHom) ^ n)) →ₗ[B]
      C ⧸ (RingHom.ker σ.toRingHom) ^ (n + 1) := by
  let μ := (Submodule.map ((RingHom.ker σ.toRingHom) ^ (n + 1)).mkQ
      (RingHom.ker σ.toRingHom)).subtype.comp
    (regularPrincipalJetMulEquiv (RingHom.ker σ.toRingHom) ht hI n).toLinearMap
  exact (Algebra.linearMap B (C ⧸ (RingHom.ker σ.toRingHom) ^ (n + 1))).coprod
    (μ.restrictScalars B)

theorem principalAugmentationJetStepMap_apply_mk
    (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) (n : ℕ) (b : B) (x : C) :
    principalAugmentationJetStepMap σ ht hI n
        (b, Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ n) x) =
      Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1))
        (algebraMap B C b + x * t) := by
  rfl

theorem principalAugmentationJetStepMap_bijective
    (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) (n : ℕ) :
    Function.Bijective (principalAugmentationJetStepMap σ ht hI n) := by
  have ht0 : σ t = 0 := by
    change t ∈ RingHom.ker σ.toRingHom
    rw [hI]
    exact Ideal.mem_span_singleton_self t
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply le_antisymm ?_ bot_le
    rintro ⟨b, q⟩ hq
    apply (Submodule.mem_bot B).mpr
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [LinearMap.mem_ker, principalAugmentationJetStepMap_apply_mk,
      Ideal.Quotient.eq_zero_iff_mem] at hq
    have hb : b = 0 := by
      have hh := (Ideal.pow_le_self (Nat.succ_ne_zero n)) hq
      change σ (algebraMap B C b + x * t) = 0 at hh
      simpa [ht0] using! hh
    subst b
    have hxt : x * t ∈ Ideal.span {t} * (RingHom.ker σ.toRingHom) ^ n := by
      simpa only [map_zero, zero_add, pow_succ', hI] using! hq
    have hx : x ∈ (RingHom.ker σ.toRingHom) ^ n :=
      (AnthropicDivisorSum.mul_mem_span_singleton_mul_iff ht
        ((RingHom.ker σ.toRingHom) ^ n) x).mp hxt
    exact Prod.ext rfl (Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  · intro q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hx : x - algebraMap B C (σ x) ∈ Ideal.span {t} := by
      rw [← hI]
      change σ (x - algebraMap B C (σ x)) = 0
      simp
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hx
    refine ⟨(σ x, Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ n) y), ?_⟩
    rw [principalAugmentationJetStepMap_apply_mk, hy, ← add_sub_assoc,
      add_sub_cancel_left]

/-- The canonical one-step jet decomposition, with inverse
`(b, [x]) ↦ [algebraMap b + x * t]`. -/
def principalAugmentationJetSplitEquiv
    (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) (n : ℕ) :
    (C ⧸ (RingHom.ker σ.toRingHom) ^ (n + 1)) ≃ₗ[B]
      B × (C ⧸ (RingHom.ker σ.toRingHom) ^ n) :=
  (LinearEquiv.ofBijective (principalAugmentationJetStepMap σ ht hI n)
    (principalAugmentationJetStepMap_bijective σ ht hI n)).symm

theorem principalAugmentationJetSplitEquiv_symm_apply_mk
    (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) (n : ℕ) (b : B) (x : C) :
    (principalAugmentationJetSplitEquiv σ ht hI n).symm
        (b, Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ n) x) =
      Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1))
        (algebraMap B C b + x * t) :=
  principalAugmentationJetStepMap_apply_mk σ ht hI n b x

end VasiuICM

#print axioms VasiuICM.regularPrincipalJetMulEquiv
#print axioms VasiuICM.principalAugmentationJetStepMap_bijective
#print axioms VasiuICM.principalAugmentationJetSplitEquiv
#print axioms VasiuICM.principalAugmentationJetSplitEquiv_symm_apply_mk
