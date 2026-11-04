import RequestProject.Reuse.NormalOriginalSourceTensorHodgeMorphism

noncomputable section
namespace VasiuICM
open TensorProduct
variable (A : Type*) (B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
  (P : Type*) (P' : Type*)
  [AddCommGroup P] [Module A P] [AddCommGroup P'] [Module A P']
  (Q : Submodule A P) (Q' : Submodule A P')
  (g : P →ₗ[A] P') (hg : ∀ q : Q, g (q : P) ∈ Q')

include hg

example :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f Q'
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f Q'
    letI := ringHomTensorTargetModule A B f P'
    ∀ x : ringHomTensorCarrier A B f P, x ∈ LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) →
      ringHomTensorMap A B f P P' g x ∈ LinearMap.range (ringHomTensorMap A B f Q' P' Q'.subtype) :=
  normalOriginalSourceTensorMap_preserves_hodge A B f P P' Q Q' g hg

example :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f Q'
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f Q'
    letI := ringHomTensorTargetModule A B f P'
    (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) →ₗ[B] (LinearMap.range (ringHomTensorMap A B f Q' P' Q'.subtype)) :=
  normalOriginalSourceTensorHodgeMorphism A B f P P' Q Q' g hg

example :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f Q'
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f Q'
    letI := ringHomTensorTargetModule A B f P'
    ∀ q : LinearMap.range (ringHomTensorMap A B f Q P Q.subtype),
      ((normalOriginalSourceTensorHodgeMorphism A B f P P' Q Q' g hg q : LinearMap.range (ringHomTensorMap A B f Q' P' Q'.subtype)) : ringHomTensorCarrier A B f P') =
        ringHomTensorMap A B f P P' g (q : ringHomTensorCarrier A B f P) :=
  normalOriginalSourceTensorHodgeMorphism_coe A B f P P' Q Q' g hg

example :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f Q'
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f Q'
    letI := ringHomTensorTargetModule A B f P'
    ∀ q : Q,
      normalOriginalSourceTensorHodgeMorphism A B f P P' Q Q' g hg (normalOriginalSourceTensorHodgeGenerator A B f P Q q) =
        normalOriginalSourceTensorHodgeGenerator A B f P' Q' ⟨g (q : P), hg q⟩ :=
  normalOriginalSourceTensorHodgeMorphism_generator A B f P P' Q Q' g hg

end VasiuICM
