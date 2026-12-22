import Mathlib.RingTheory.WittVector.TeichmullerSeries
import Mathlib.RingTheory.AdicCompletion.Noetherian

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k A : Type*) [CommRing k] [CharP k p] [PerfectRing k p]
variable [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

theorem wittTeichmullerLocalHom_ext (hp : (p:A) ∈ IsLocalRing.maximalIdeal A)
    (f g : WittVector p k →+* A)
    (h : ∀ a : k, f (WittVector.teichmuller p a) = g (WittVector.teichmuller p a)) : f=g := by
  apply RingHom.ext
  intro a
  apply sub_eq_zero.mp
  apply IsHausdorff.haus (I := IsLocalRing.maximalIdeal A) inferInstance
  intro N
  let I := (IsLocalRing.maximalIdeal A)^N
  let q : A →+* A ⧸ I := Ideal.Quotient.mk I
  have hnil : IsNilpotent (p : A ⧸ I) := by
    refine ⟨N, ?_⟩
    rw [← map_natCast q p, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hp N)
  have he := WittVector.eq_of_apply_teichmuller_eq (q.comp f) (q.comp g) hnil
    (fun b => congrArg q (h b))
  have hm : f a-g a ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (f a-g a) = 0
    rw [map_sub, sub_eq_zero]
    exact RingHom.congr_fun he a
  simpa only [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top] using! hm

end VasiuICM
