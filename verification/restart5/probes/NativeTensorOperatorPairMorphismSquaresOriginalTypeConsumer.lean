import RequestProject.Reuse.NativeTensorOperatorPairMorphismSquares

noncomputable section
namespace VasiuICM
variable (A : Type*) (B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
  (P : Type*) (P' : Type*)
  [AddCommGroup P] [Module A P] [AddCommGroup P'] [Module A P']
  (Q : Submodule A P) (Q' : Submodule A P')
  (σ : A →+* A) (τ : B →+* B)
  (F : P →ₛₗ[σ] P) (D : Q →ₛₗ[σ] P)
  (F' : P' →ₛₗ[σ] P') (D' : Q' →ₛₗ[σ] P')
  (g : P →ₗ[A] P') (hg : ∀ q : Q, g (q : P) ∈ Q')
  (gq : Q →ₗ[A] Q') (hcoe : ∀ q : Q, (gq q : P') = g (q : P))
  (hgF : ∀ v : P, g (F v) = F' (g v))
  (hgD : ∀ q : Q, g (D q) = D' (gq q))

example :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f Q'
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f Q'
    letI := ringHomTensorTargetModule A B f P'
    ∀ (ops : (ringHomTensorCarrier A B f P →ₛₗ[τ] ringHomTensorCarrier A B f P) × ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) →ₛₗ[τ] ringHomTensorCarrier A B f P)) (ops' : (ringHomTensorCarrier A B f P' →ₛₗ[τ] ringHomTensorCarrier A B f P') × ((LinearMap.range (ringHomTensorMap A B f Q' P' Q'.subtype)) →ₛₗ[τ] ringHomTensorCarrier A B f P')),
    ((∀ v : P, ops.1 (ringHomTensorTmul A B f P 1 v) = ringHomTensorTmul A B f P 1 (F v)) ∧
      (∀ q : Q, ops.2 (normalOriginalSourceTensorHodgeGenerator A B f P Q q) =
        ringHomTensorTmul A B f P 1 (D q))) →
    ((∀ v : P', ops'.1 (ringHomTensorTmul A B f P' 1 v) = ringHomTensorTmul A B f P' 1 (F' v)) ∧
      (∀ q : Q', ops'.2 (normalOriginalSourceTensorHodgeGenerator A B f P' Q' q) =
        ringHomTensorTmul A B f P' 1 (D' q))) →
    (ringHomTensorMap A B f P P' g).comp ops.1 =
      ops'.1.comp (ringHomTensorMap A B f P P' g) ∧
    (ringHomTensorMap A B f P P' g).comp ops.2 =
      ops'.2.comp (normalOriginalSourceTensorHodgeMorphism A B f P P' Q Q' g hg)
 :=
  nativeTensorOperatorPair_morphism_squares A B f P P' Q Q' σ τ F D F' D' g hg gq hcoe hgF hgD

end VasiuICM
