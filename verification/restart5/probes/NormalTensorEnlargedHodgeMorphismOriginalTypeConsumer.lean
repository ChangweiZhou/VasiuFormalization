import RequestProject.Reuse.NormalTensorEnlargedHodgeMorphism
set_option pp.universes true
noncomputable section
namespace VasiuICM
open TensorProduct
universe uA uB uP uP2
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B) (J : Ideal B)
  (P : Type uP) (P' : Type uP2)
  [AddCommGroup P] [Module A P] [AddCommGroup P'] [Module A P']
  (Q : Submodule A P) (Q' : Submodule A P')
  (g : P →ₗ[A] P') (hg : ∀ q : Q, g (q : P) ∈ Q')

include hg

theorem consume_normalTensorEnlargedHodgeMorphism_preserves :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f Q'
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f Q'
    letI := ringHomTensorTargetModule A B f P'
    ∀ x : (ringHomTensorCarrier A B f P), x ∈ ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P)) → (ringHomTensorMap A B f P P' g) x ∈ ((LinearMap.range (ringHomTensorMap A B f Q' P' Q'.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P'))) : Submodule B (ringHomTensorCarrier A B f P')) := normalTensorEnlargedHodgeMorphism_preserves A B f J P P' Q Q' g hg

def consume_normalTensorEnlargedHodgeMorphism :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f Q'
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f Q'
    letI := ringHomTensorTargetModule A B f P'
    ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P)) →ₗ[B] ↥((LinearMap.range (ringHomTensorMap A B f Q' P' Q'.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P'))) : Submodule B (ringHomTensorCarrier A B f P')) := normalTensorEnlargedHodgeMorphism A B f J P P' Q Q' g hg

theorem consume_normalTensorEnlargedHodgeMorphism_coe :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f Q'
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f Q'
    letI := ringHomTensorTargetModule A B f P'
    ∀ q : ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P)), (normalTensorEnlargedHodgeMorphism A B f J P P' Q Q' g hg q : (ringHomTensorCarrier A B f P')) = (ringHomTensorMap A B f P P' g) (q : (ringHomTensorCarrier A B f P)) := normalTensorEnlargedHodgeMorphism_coe A B f J P P' Q Q' g hg

theorem consume_normalTensorEnlargedHodgeMorphism_generator :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f Q'
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f Q'
    letI := ringHomTensorTargetModule A B f P'
    ∀ q : Q,
      normalTensorEnlargedHodgeMorphism A B f J P P' Q Q' g hg (normalTensorEnlargedHodgeGenerator A B f J P Q q) =
      normalTensorEnlargedHodgeGenerator A B f J P' Q' ⟨g (q : P), hg q⟩ := normalTensorEnlargedHodgeMorphism_generator A B f J P P' Q Q' g hg

end VasiuICM
