import RequestProject.Reuse.IdealCoefficientHodgeInduction
noncomputable section
open TensorProduct
namespace IdealCoefficientHodgeInductionOriginalConsumer
open VasiuICM
universe uR uS uL uT uP
variable (R : Type uR) [CommRing R]
  (l : Type uL) (t : Type uT) [Fintype l] [Fintype t]
  (P : Type uP) [AddCommGroup P] [Module R P]
  (e : ((l → R) × (t → R)) ≃ₗ[R] P)
  (S : Type uS) [CommRing S] (f : R →+* S) (K : Ideal S)
  (I : Ideal R) (J : Ideal S) (Q : Submodule R P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion R I l t))
  (hIJ : I ≤ Ideal.comap f J)

include hQ hIJ in
theorem consume_idealCoefficientHodge_induction :
    letI := Module.compHom S f;
    letI := Module.compHom K f;
    letI := ringHomTensorAddCommGroup R S f Q;
    letI := ringHomTensorTargetModule R S f Q;
    letI := ringHomTensorAddCommGroup R S f P;
    letI := ringHomTensorTargetModule R S f P;
    ∀ (H : K ⊗[R] P → Prop), H 0 →
      (∀ x y, H x → H y → H (x + y)) →
      (∀ (k : K) (q : Q), H (k ⊗ₜ[R] (q : P))) →
      (∀ (k : K) (x : P), (k : S) ∈ J → H (k ⊗ₜ[R] x)) →
      ∀ y : K ⊗[R] P,
        idealCoefficientTensorInclusion R P S f K y ∈
          (LinearMap.range (ringHomTensorMap R S f Q P Q.subtype) ⊔
            J • (⊤ : Submodule S (ringHomTensorCarrier R S f P))) → H y := by
  exact VasiuICM.idealCoefficientHodge_induction R l t P e S f K I J Q hQ hIJ
end IdealCoefficientHodgeInductionOriginalConsumer
