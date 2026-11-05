import RequestProject.Reuse.WittNilpotentIdealQuotientSpecialization

set_option pp.universes true
noncomputable section
namespace WittNilpotentIdealQuotientSpecializationOriginalConsumer
open VasiuICM
universe uA
variable (p : ℕ) [Fact p.Prime] (A : Type uA) [CommRing A] (K K' : Ideal A)

def consume_wittNilpotentIdealQuotientMap :
    wittRestrictedIdeal p A K →ₛₗ[WittVector.map (p := p) (Ideal.Quotient.mk K')]
      wittRestrictedIdeal p (A ⧸ K') (Ideal.map (Ideal.Quotient.mk K') K) :=
  VasiuICM.wittNilpotentIdealQuotientMap p A K K'

theorem consume_wittNilpotentIdealQuotientMap_coeff (z : wittRestrictedIdeal p A K) (i : ℕ) :
    (wittNilpotentIdealQuotientMap p A K K' z : WittVector p (A ⧸ K')).coeff i =
      Ideal.Quotient.mk K' ((z : WittVector p A).coeff i) :=
  VasiuICM.wittNilpotentIdealQuotientMap_coeff p A K K' z i

theorem consume_wittNilpotentIdealQuotient_image_pow (n : ℕ) (hK : K^n = ⊥) :
    (Ideal.map (Ideal.Quotient.mk K') K)^n = ⊥ :=
  VasiuICM.wittNilpotentIdealQuotient_image_pow A K K' n hK

theorem consume_wittNilpotentIdealQuotientMap_surjective (n : ℕ) (hK : K^n = ⊥) :
    Function.Surjective (wittNilpotentIdealQuotientMap p A K K') :=
  VasiuICM.wittNilpotentIdealQuotientMap_surjective p A K K' n hK

theorem consume_wittNilpotentIdealQuotientMap_zero_head_surjective (n : ℕ) (hK : K^n = ⊥)
    (w : wittRestrictedIdeal p (A ⧸ K') (Ideal.map (Ideal.Quotient.mk K') K))
    (hw : (w : WittVector p (A ⧸ K')).coeff 0 = 0) :
    ∃ u : wittRestrictedIdeal p A K, (u : WittVector p A).coeff 0 = 0 ∧
      wittNilpotentIdealQuotientMap p A K K' u = w :=
  VasiuICM.wittNilpotentIdealQuotientMap_zero_head_surjective p A K K' n hK w hw

theorem consume_wittNilpotentIdealQuotientMap_kernel_iff (n : ℕ) (hK : K^n = ⊥)
    (z : wittRestrictedIdeal p A K) :
    wittNilpotentIdealQuotientMap p A K K' z = 0 ↔
      (z : WittVector p A) ∈ wittRestrictedIdeal p A K' :=
  VasiuICM.wittNilpotentIdealQuotientMap_kernel_iff p A K K' n hK z

theorem consume_wittRestrictedIdeal_mono_of_le (hle : K' ≤ K) :
    wittRestrictedIdeal p A K' ≤ wittRestrictedIdeal p A K :=
  VasiuICM.wittRestrictedIdeal_mono_of_le p A K K' hle

theorem consume_wittNilpotentIdealQuotient_kernel_ideal (hle : K' ≤ K)
    (n : ℕ) (hK : K^n = ⊥) :
    RingHom.ker (WittVector.map (p := p) (Ideal.Quotient.mk K')) ⊓
      wittRestrictedIdeal p A K = wittRestrictedIdeal p A K' :=
  VasiuICM.wittNilpotentIdealQuotient_kernel_ideal p A K K' hle n hK

end WittNilpotentIdealQuotientSpecializationOriginalConsumer
