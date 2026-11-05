import RequestProject.Reuse.WittNilpotentRelativeIdealQuotient
noncomputable section
namespace VasiuICM
universe uA uB uC
variable (A : Type uA) (B : Type uB) (C : Type uC)
  [CommRing A] [CommRing B] [CommRing C]
  (q : B →+* C) (a : B →+* A) (b : C →+* A)
  (hq : Function.Surjective q) (hba : b.comp q = a)

include hq hba in
theorem compatibleAugmentation_map_kernel : Ideal.map q (RingHom.ker a) = RingHom.ker b := by
  ext y
  rw [Ideal.mem_map_iff_of_surjective q hq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change b (q x) = 0
    exact (DFunLike.congr_fun hba x).trans hx
  · intro hy
    obtain ⟨x, rfl⟩ := hq y
    refine ⟨x, ?_, rfl⟩
    change a x = 0
    exact (DFunLike.congr_fun hba x).symm.trans hy

include hq hba in
theorem compatibleAugmentation_target_kernel_pow (n : ℕ) (hn : (RingHom.ker a)^n = ⊥) :
    (RingHom.ker b)^n = ⊥ := by
  rw [← compatibleAugmentation_map_kernel A B C q a b hq hba, ← Ideal.map_pow, hn, Ideal.map_bot]

variable (p : ℕ) [Fact p.Prime]
include hq hba in
theorem wittCompatibleAugmentation_relative_lift (n : ℕ) (hn : (RingHom.ker a)^n = ⊥)
    (w : wittRestrictedIdeal p C (RingHom.ker b)) :
    ∃ u : wittRestrictedIdeal p B (RingHom.ker a), WittVector.map q (u : WittVector p B) = w := by
  have he := compatibleAugmentation_map_kernel A B C q a b hq hba
  let w' : wittRestrictedIdeal p C (Ideal.map q (RingHom.ker a)) := ⟨w, by rw [he]; exact w.property⟩
  have hn' : (Ideal.map q (RingHom.ker a))^n = ⊥ := by rw [← Ideal.map_pow, hn, Ideal.map_bot]
  obtain ⟨u, hu⟩ := wittRestrictedRelativeIdealMap_surjective p B C q (RingHom.ker a) hq n hn' w'
  exact ⟨u, congrArg (fun z : wittRestrictedIdeal p C (Ideal.map q (RingHom.ker a)) => (z : WittVector p C)) hu⟩

include hq hba in
theorem wittCompatibleAugmentation_relative_zero_head_lift (n : ℕ) (hn : (RingHom.ker a)^n = ⊥)
    (w : wittRestrictedIdeal p C (RingHom.ker b)) (hw : (w : WittVector p C).coeff 0 = 0) :
    ∃ u : wittRestrictedIdeal p B (RingHom.ker a), (u : WittVector p B).coeff 0 = 0 ∧
      WittVector.map q (u : WittVector p B) = w := by
  have he := compatibleAugmentation_map_kernel A B C q a b hq hba
  let w' : wittRestrictedIdeal p C (Ideal.map q (RingHom.ker a)) := ⟨w, by rw [he]; exact w.property⟩
  have hn' : (Ideal.map q (RingHom.ker a))^n = ⊥ := by rw [← Ideal.map_pow, hn, Ideal.map_bot]
  obtain ⟨u, hzero, hu⟩ := wittRestrictedRelativeIdealMap_zero_head_surjective p B C q (RingHom.ker a) hq n hn' w' hw
  exact ⟨u, hzero, congrArg (fun z : wittRestrictedIdeal p C (Ideal.map q (RingHom.ker a)) => (z : WittVector p C)) hu⟩
end VasiuICM
set_option pp.universes true
#check @VasiuICM.compatibleAugmentation_map_kernel
#print axioms VasiuICM.compatibleAugmentation_map_kernel
#check @VasiuICM.compatibleAugmentation_target_kernel_pow
#print axioms VasiuICM.compatibleAugmentation_target_kernel_pow
#check @VasiuICM.wittCompatibleAugmentation_relative_lift
#print axioms VasiuICM.wittCompatibleAugmentation_relative_lift
#check @VasiuICM.wittCompatibleAugmentation_relative_zero_head_lift
#print axioms VasiuICM.wittCompatibleAugmentation_relative_zero_head_lift
