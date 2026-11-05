import RequestProject.Reuse.RingHomTensorSemilinearTargetExt
import RequestProject.Reuse.NormalOriginalSourceTensorOperators

noncomputable section
namespace VasiuICM
open TensorProduct
universe uA uB uC uP uN
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
  (P : Type uP) [AddCommGroup P] [Module A P]
  (C : Type uC) [CommRing C] (N : Type uN) [AddCommGroup N] [Module C N] (τ : B →+* C)

variable (Q : Submodule A P)

theorem normalOriginalSourceTensorHodgeSemilinearTarget_ext_generator :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    ∀ (d1 d2 : (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) →ₛₗ[τ] N),
      (∀ q : Q, d1 (normalOriginalSourceTensorHodgeGenerator A B f P Q q) =
        d2 (normalOriginalSourceTensorHodgeGenerator A B f P Q q)) →
      d1 = d2 := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  intro d1 d2 h
  let tQ := ringHomTensorMap A B f Q P Q.subtype
  have hcomp : d1.comp tQ.rangeRestrict = d2.comp tQ.rangeRestrict := by
    apply ringHomTensorSemilinearTarget_ext_tmul_one A B f Q C N τ
    intro q
    exact h q
  apply LinearMap.ext
  intro q
  obtain ⟨x, hx⟩ := q
  obtain ⟨z, rfl⟩ := hx
  exact LinearMap.congr_fun hcomp z

end VasiuICM
