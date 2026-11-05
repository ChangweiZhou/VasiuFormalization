import RequestProject.Reuse.WittCompatibleAugmentationQuotient
set_option pp.universes true
noncomputable section
namespace WittCompatibleAugmentationQuotientConsumer
open VasiuICM
universe uA uB uC
variable (A : Type uA) (B : Type uB) (C : Type uC)
  [CommRing A] [CommRing B] [CommRing C]
  (q : B →+* C) (a : B →+* A) (b : C →+* A)
  (hq : Function.Surjective q) (hba : b.comp q = a)

include hq hba in
theorem consume_compatibleAugmentation_map_kernel : Ideal.map q (RingHom.ker a) = RingHom.ker b :=
  VasiuICM.compatibleAugmentation_map_kernel A B C q a b hq hba

include hq hba in
theorem consume_compatibleAugmentation_target_kernel_pow (n : ℕ) (hn : (RingHom.ker a)^n = ⊥) :
    (RingHom.ker b)^n = ⊥ :=
  VasiuICM.compatibleAugmentation_target_kernel_pow A B C q a b hq hba n hn

variable (p : ℕ) [Fact p.Prime]
include hq hba in
theorem consume_wittCompatibleAugmentation_relative_lift (n : ℕ) (hn : (RingHom.ker a)^n = ⊥)
    (w : wittRestrictedIdeal p C (RingHom.ker b)) :
    ∃ u : wittRestrictedIdeal p B (RingHom.ker a), WittVector.map q (u : WittVector p B) = w :=
  VasiuICM.wittCompatibleAugmentation_relative_lift A B C q a b hq hba p n hn w

include hq hba in
theorem consume_wittCompatibleAugmentation_relative_zero_head_lift (n : ℕ) (hn : (RingHom.ker a)^n = ⊥)
    (w : wittRestrictedIdeal p C (RingHom.ker b)) (hw : (w : WittVector p C).coeff 0 = 0) :
    ∃ u : wittRestrictedIdeal p B (RingHom.ker a), (u : WittVector p B).coeff 0 = 0 ∧
      WittVector.map q (u : WittVector p B) = w :=
  VasiuICM.wittCompatibleAugmentation_relative_zero_head_lift A B C q a b hq hba p n hn w hw

end WittCompatibleAugmentationQuotientConsumer
