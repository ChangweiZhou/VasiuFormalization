import RequestProject.Reuse.WittNilpotentRelativeIdealQuotient
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable section
namespace VasiuICM
universe uA
variable (p : ℕ) [Fact p.Prime] (A : Type uA) [CommRing A]
  (K K' : Ideal A)

/-- Actual coefficient quotient map, with no ring section. -/
def wittNilpotentIdealQuotientMap :
    wittRestrictedIdeal p A K →ₛₗ[WittVector.map (p := p) (Ideal.Quotient.mk K')]
      wittRestrictedIdeal p (A ⧸ K') (Ideal.map (Ideal.Quotient.mk K') K) :=
  wittRestrictedRelativeIdealMap p A (A ⧸ K') (Ideal.Quotient.mk K') K

theorem wittNilpotentIdealQuotientMap_coeff (z : wittRestrictedIdeal p A K) (i : ℕ) :
    (wittNilpotentIdealQuotientMap p A K K' z : WittVector p (A ⧸ K')).coeff i =
      Ideal.Quotient.mk K' ((z : WittVector p A).coeff i) := rfl

/-- Nilpotence descends with the same exponent. -/
theorem wittNilpotentIdealQuotient_image_pow (n : ℕ) (hK : K^n = ⊥) :
    (Ideal.map (Ideal.Quotient.mk K') K)^n = ⊥ := by
  rw [← Ideal.map_pow, hK, Ideal.map_bot]

theorem wittNilpotentIdealQuotientMap_surjective (n : ℕ) (hK : K^n = ⊥) :
    Function.Surjective (wittNilpotentIdealQuotientMap p A K K') :=
  wittRestrictedRelativeIdealMap_surjective p A (A ⧸ K') (Ideal.Quotient.mk K') K
    Ideal.Quotient.mk_surjective n (wittNilpotentIdealQuotient_image_pow A K K' n hK)

theorem wittNilpotentIdealQuotientMap_zero_head_surjective (n : ℕ) (hK : K^n = ⊥)
    (w : wittRestrictedIdeal p (A ⧸ K') (Ideal.map (Ideal.Quotient.mk K') K))
    (hw : (w : WittVector p (A ⧸ K')).coeff 0 = 0) :
    ∃ u : wittRestrictedIdeal p A K, (u : WittVector p A).coeff 0 = 0 ∧
      wittNilpotentIdealQuotientMap p A K K' u = w :=
  wittRestrictedRelativeIdealMap_zero_head_surjective p A (A ⧸ K') (Ideal.Quotient.mk K') K
    Ideal.Quotient.mk_surjective n (wittNilpotentIdealQuotient_image_pow A K K' n hK) w hw

/-- The native quotient kernel is read as K', not an abstract kernel placeholder. -/
theorem wittNilpotentIdealQuotientMap_kernel_iff (n : ℕ) (hK : K^n = ⊥)
    (z : wittRestrictedIdeal p A K) :
    wittNilpotentIdealQuotientMap p A K K' z = 0 ↔
      (z : WittVector p A) ∈ wittRestrictedIdeal p A K' := by
  simpa only [wittNilpotentIdealQuotientMap, Ideal.mk_ker] using!
    wittRestrictedRelativeIdealMap_kernel_restricted_iff p A (A ⧸ K')
      (Ideal.Quotient.mk K') K n hK z

/-- Inclusion of coefficient ideals induces inclusion of the actual restricted ideals. -/
theorem wittRestrictedIdeal_mono_of_le (hle : K' ≤ K) :
    wittRestrictedIdeal p A K' ≤ wittRestrictedIdeal p A K := by
  intro z hz
  constructor
  · intro i
    exact hle (hz.1 i)
  · intro n
    obtain ⟨M, hM⟩ := hz.2 n
    exact ⟨M, fun i hi => Ideal.pow_right_mono hle n (hM i hi)⟩

/-- Exact ideal kernel for K'≤K: the intersection is the restricted ideal of K'. -/
theorem wittNilpotentIdealQuotient_kernel_ideal (hle : K' ≤ K)
    (n : ℕ) (hK : K^n = ⊥) :
    RingHom.ker (WittVector.map (p := p) (Ideal.Quotient.mk K')) ⊓
      wittRestrictedIdeal p A K = wittRestrictedIdeal p A K' := by
  ext z
  constructor
  · rintro ⟨hz, hrest⟩
    apply (wittNilpotentIdealQuotientMap_kernel_iff p A K K' n hK ⟨z, hrest⟩).mp
    apply Subtype.ext
    exact hz
  · intro hz
    constructor
    · apply (WittVector.map_eq_zero_iff (Ideal.Quotient.mk K')).mpr
      intro i
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hz.1 i)
    · exact wittRestrictedIdeal_mono_of_le p A K K' hle hz

end VasiuICM

set_option pp.universes true
#check @VasiuICM.wittNilpotentIdealQuotientMap
#print axioms VasiuICM.wittNilpotentIdealQuotientMap
#check @VasiuICM.wittNilpotentIdealQuotientMap_surjective
#print axioms VasiuICM.wittNilpotentIdealQuotientMap_surjective
#check @VasiuICM.wittNilpotentIdealQuotientMap_zero_head_surjective
#print axioms VasiuICM.wittNilpotentIdealQuotientMap_zero_head_surjective
#check @VasiuICM.wittNilpotentIdealQuotient_kernel_ideal
#print axioms VasiuICM.wittNilpotentIdealQuotient_kernel_ideal
