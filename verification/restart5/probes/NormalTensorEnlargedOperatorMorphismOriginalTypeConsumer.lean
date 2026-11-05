import RequestProject.Reuse.NormalTensorEnlargedOperatorMorphism
set_option pp.universes true
noncomputable section
namespace VasiuICM
open TensorProduct
universe uA uB uP uP2
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B) (J : Ideal B)
  (P : Type uP) (P' : Type uP2)
  [AddCommGroup P] [Module A P] [AddCommGroup P'] [Module A P']
  (Q : Submodule A P) (Q' : Submodule A P')
  (σ : A →+* A) (τ : B →+* B)
  (g : P →ₗ[A] P') (hg : ∀ q : Q, g (q : P) ∈ Q')

include hg

theorem consume_normalTensorEnlargedOperators_intertwine :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f Q'
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f Q'
    letI := ringHomTensorTargetModule A B f P'
    ∀ (F : P →ₛₗ[σ] P) (F' : P' →ₛₗ[σ] P')
      (D : Q →ₛₗ[σ] P) (D' : Q' →ₛₗ[σ] P')
      (FT : (ringHomTensorCarrier A B f P) →ₛₗ[τ] (ringHomTensorCarrier A B f P)) (FT' : (ringHomTensorCarrier A B f P') →ₛₗ[τ] (ringHomTensorCarrier A B f P'))
      (DT : ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P)) →ₛₗ[τ] (ringHomTensorCarrier A B f P)) (DT' : ↥((LinearMap.range (ringHomTensorMap A B f Q' P' Q'.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P'))) : Submodule B (ringHomTensorCarrier A B f P')) →ₛₗ[τ] (ringHomTensorCarrier A B f P'))
      (δ : J →ₛₗ[τ] B),
      (∀ v, FT (ringHomTensorTmul A B f P 1 v) = (ringHomTensorTmul A B f P 1 (F v))) →
      (∀ v, FT' (ringHomTensorTmul A B f P' 1 v) = (ringHomTensorTmul A B f P' 1 (F' v))) →
      (∀ q, DT (normalTensorEnlargedHodgeGenerator A B f J P Q q) = (ringHomTensorTmul A B f P 1 (D q))) →
      (∀ q, DT' (normalTensorEnlargedHodgeGenerator A B f J P' Q' q) = (ringHomTensorTmul A B f P' 1 (D' q))) →
      (∀ (a : J) (v : (ringHomTensorCarrier A B f P)) (q : ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P))), (q : (ringHomTensorCarrier A B f P)) = (a:B) • v → DT q = δ a • FT v) →
      (∀ (a : J) (v : (ringHomTensorCarrier A B f P')) (q : ↥((LinearMap.range (ringHomTensorMap A B f Q' P' Q'.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P'))) : Submodule B (ringHomTensorCarrier A B f P'))), (q : (ringHomTensorCarrier A B f P')) = (a:B) • v → DT' q = δ a • FT' v) →
      (∀ v, g (F v) = F' (g v)) →
      (∀ q : Q, g (D q) = D' ⟨g (q:P), hg q⟩) →
      (∀ v, (ringHomTensorMap A B f P P' g) (FT v) = FT' ((ringHomTensorMap A B f P P' g) v)) ∧
      (∀ q, (ringHomTensorMap A B f P P' g) (DT q) = DT' ((normalTensorEnlargedHodgeMorphism A B f J P P' Q Q' g hg) q)) := normalTensorEnlargedOperators_intertwine A B f J P P' Q Q' σ τ g hg
end VasiuICM
