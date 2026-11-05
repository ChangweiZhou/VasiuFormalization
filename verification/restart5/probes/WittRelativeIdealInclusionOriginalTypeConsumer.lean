import RequestProject.Reuse.WittRelativeIdealInclusion
noncomputable section
open TensorProduct
namespace VasiuICM
universe uR uB uP
variable (p : ℕ) [Fact p.Prime] (R : Type uR) [CommRing R]
  (B : Type uB) [CommRing B] (s : R →+* WittVector p B)
  (K L : Ideal B) (hKL : K ≤ L)

def wittRelativeIdealInclusionLinear_originalType :
    letI := Module.compHom (wittRestrictedIdeal p B K) s;
    letI := Module.compHom (wittRestrictedIdeal p B L) s;
    wittRestrictedIdeal p B K →ₗ[R] wittRestrictedIdeal p B L := by
  exact wittRelativeIdealInclusionLinear p R B s K L hKL

theorem wittRelativeIdealInclusionLinear_coe_originalType (z : wittRestrictedIdeal p B K) :
    ((wittRelativeIdealInclusionLinear p R B s K L hKL z) : WittVector p B) = z := by
  exact wittRelativeIdealInclusionLinear_coe p R B s K L hKL z

variable (P : Type uP) [AddCommGroup P] [Module R P]

def wittRelativeIdealInclusionTensor_originalType :
    letI := Module.compHom (wittRestrictedIdeal p B K) s;
    letI := Module.compHom (wittRestrictedIdeal p B L) s;
    ((wittRestrictedIdeal p B K) ⊗[R] P) →ₗ[R] ((wittRestrictedIdeal p B L) ⊗[R] P) := by
  exact wittRelativeIdealInclusionTensor p R B s K L hKL P

theorem wittRelativeIdealInclusionTensor_tmul_originalType (z : wittRestrictedIdeal p B K) (x : P) :
    letI := Module.compHom (wittRestrictedIdeal p B K) s;
    letI := Module.compHom (wittRestrictedIdeal p B L) s;
    wittRelativeIdealInclusionTensor p R B s K L hKL P (z ⊗ₜ[R] x) =
      wittRelativeIdealInclusionLinear p R B s K L hKL z ⊗ₜ[R] x := by
  exact wittRelativeIdealInclusionTensor_tmul p R B s K L hKL P z x

end VasiuICM
