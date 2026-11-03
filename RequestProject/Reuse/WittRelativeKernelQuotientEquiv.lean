import RequestProject.Reuse.WittRelativeMapKernel
import Mathlib.Algebra.Module.Submodule.Equiv

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A B : Type*) [CommRing A] [CommRing B] (f : A →+* B)

theorem wittRelativeKernel_eq_quotientKernel :
    RingHom.ker (WittVector.map f : WittVector p A →+* WittVector p B) =
      RingHom.ker (WittVector.map (Ideal.Quotient.mk (RingHom.ker f)) :
        WittVector p A →+* WittVector p (A ⧸ RingHom.ker f)) := by
  ext w
  rw [wittRelativeMapKernel_coeff_iff]
  exact wittCoefficients_mem_ideal_iff p A (RingHom.ker f) w

def wittRelativeKernelQuotientEquiv :
    RingHom.ker (WittVector.map f : WittVector p A →+* WittVector p B) ≃ₗ[WittVector p A]
      RingHom.ker (WittVector.map (Ideal.Quotient.mk (RingHom.ker f)) :
        WittVector p A →+* WittVector p (A ⧸ RingHom.ker f)) :=
  LinearEquiv.ofEq _ _ (wittRelativeKernel_eq_quotientKernel p A B f)

theorem wittRelativeKernelQuotientEquiv_coe
    (z : RingHom.ker (WittVector.map f : WittVector p A →+* WittVector p B)) :
    (wittRelativeKernelQuotientEquiv p A B f z : WittVector p A) = z := rfl

theorem wittRelativeKernelQuotientEquiv_symm_coe
    (z : RingHom.ker (WittVector.map (Ideal.Quotient.mk (RingHom.ker f)) :
        WittVector p A →+* WittVector p (A ⧸ RingHom.ker f))) :
    ((wittRelativeKernelQuotientEquiv p A B f).symm z : WittVector p A) = z := rfl
end VasiuICM
