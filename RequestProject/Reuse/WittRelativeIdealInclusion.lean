import RequestProject.Reuse.WittNilpotentIdealQuotientSpecialization
import Mathlib.LinearAlgebra.TensorProduct.Map
noncomputable section
open TensorProduct
namespace VasiuICM
universe uR uB uP
variable (p : ℕ) [Fact p.Prime] (R : Type uR) [CommRing R]
  (B : Type uB) [CommRing B] (s : R →+* WittVector p B)
  (K L : Ideal B) (hKL : K ≤ L)
/-- Literal inclusion of restricted Witt ideals, with the native restricted scalar action. -/
def wittRelativeIdealInclusionLinear :
    letI := Module.compHom (wittRestrictedIdeal p B K) s;
    letI := Module.compHom (wittRestrictedIdeal p B L) s;
    wittRestrictedIdeal p B K →ₗ[R] wittRestrictedIdeal p B L := by
  letI := Module.compHom (wittRestrictedIdeal p B K) s
  letI := Module.compHom (wittRestrictedIdeal p B L) s
  exact { toFun := fun z => ⟨z.val, wittRestrictedIdeal_mono_of_le p B L K hKL z.property⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
/-- Inclusion does not alter the underlying Witt vector. -/
theorem wittRelativeIdealInclusionLinear_coe (z : wittRestrictedIdeal p B K) :
    ((wittRelativeIdealInclusionLinear p R B s K L hKL z) : WittVector p B) = z := rfl
variable (P : Type uP) [AddCommGroup P] [Module R P]
/-- Tensor inclusion for the actual restricted relative coefficient modules. -/
def wittRelativeIdealInclusionTensor :
    letI := Module.compHom (wittRestrictedIdeal p B K) s;
    letI := Module.compHom (wittRestrictedIdeal p B L) s;
    ((wittRestrictedIdeal p B K) ⊗[R] P) →ₗ[R] ((wittRestrictedIdeal p B L) ⊗[R] P) :=
  letI := Module.compHom (wittRestrictedIdeal p B K) s
  letI := Module.compHom (wittRestrictedIdeal p B L) s
  (wittRelativeIdealInclusionLinear p R B s K L hKL).rTensor P
/-- Literal pure-tensor readback of the relative inclusion. -/
theorem wittRelativeIdealInclusionTensor_tmul (z : wittRestrictedIdeal p B K) (x : P) :
    letI := Module.compHom (wittRestrictedIdeal p B K) s;
    letI := Module.compHom (wittRestrictedIdeal p B L) s;
    wittRelativeIdealInclusionTensor p R B s K L hKL P (z ⊗ₜ[R] x) =
      wittRelativeIdealInclusionLinear p R B s K L hKL z ⊗ₜ[R] x := rfl
end VasiuICM
