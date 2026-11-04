import RequestProject.Reuse.NormalOriginalSourceTensorHodgeMorphism

noncomputable section
namespace VasiuICM
universe uA uB uP uP2
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
  (P : Type uP) (P' : Type uP2)
  [AddCommGroup P] [Module A P] [AddCommGroup P'] [Module A P']
  (Q : Submodule A P) (Q' : Submodule A P')
  (u : P →ₗ[A] P') (hu : ∀ q : Q, u (q : P) ∈ Q')

theorem normalOriginalSourceTensorHodgeMorphism_eq_of_ambient :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f Q'
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f Q'
    letI := ringHomTensorTargetModule A B f P'
    ∀ (g : ringHomTensorCarrier A B f P →ₗ[B] ringHomTensorCarrier A B f P')
      (gq : (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) →ₗ[B]
        (LinearMap.range (ringHomTensorMap A B f Q' P' Q'.subtype))),
      ringHomTensorMap A B f P P' u = g →
      (∀ q : LinearMap.range (ringHomTensorMap A B f Q P Q.subtype),
        (gq q : ringHomTensorCarrier A B f P') = g (q : ringHomTensorCarrier A B f P)) →
      normalOriginalSourceTensorHodgeMorphism A B f P P' Q Q' u hu = gq := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorAddCommGroup A B f Q'
  letI := ringHomTensorAddCommGroup A B f P'
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  letI := ringHomTensorTargetModule A B f Q'
  letI := ringHomTensorTargetModule A B f P'
  intro g gq hmap hcoe
  apply LinearMap.ext
  intro q
  apply Subtype.ext
  exact (normalOriginalSourceTensorHodgeMorphism_coe A B f P P' Q Q' u hu q).trans
    ((DFunLike.congr_fun hmap (q : ringHomTensorCarrier A B f P)).trans (hcoe q).symm)

end VasiuICM
