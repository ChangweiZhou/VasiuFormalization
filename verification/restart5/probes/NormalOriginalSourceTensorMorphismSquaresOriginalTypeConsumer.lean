import RequestProject.Reuse.NormalOriginalSourceTensorMorphismSquares

noncomputable section
namespace VasiuICM
variable (A : Type*) (B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
  (I : Ideal A) (J : Ideal B) (hf : Function.Surjective f) (hIJ : Ideal.comap f J = I)
  (l : Type*) (t : Type*) (l' : Type*) (t' : Type*)
  [Fintype l] [Fintype t] [Fintype l'] [Fintype t']
  (P : Type*) (P' : Type*)
  [AddCommGroup P] [Module A P] [AddCommGroup P'] [Module A P']
  (Q : Submodule A P) (Q' : Submodule A P')
  (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (e' : ((l' → A) × (t' → A)) ≃ₗ[A] P')
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (hQ' : Q'.comap e'.toLinearMap = LinearMap.range (idealNormalInclusion A I l' t'))
  (g : P →ₗ[A] P') (hg : ∀ q : Q, g (q : P) ∈ Q')

include hQ hQ' hf hIJ hg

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
      normalOriginalSourceTensorHodgeEquiv A B f I J l' t' P' Q' e' hQ' hIJ hf (normalOriginalSourceTensorHodgeMorphism A B f P P' Q Q' g hg q) = normalOriginalSourceQMorphismReduction A B f I J hf hIJ l t l' t' P P' Q Q' e e' hQ hQ' g hg (normalOriginalSourceTensorHodgeEquiv A B f I J l t P Q e hQ hIJ hf q) :=
  normalOriginalSourceTensorHodgeMorphism_intertwining A B f I J hf hIJ l t l' t' P P' Q Q' e e' hQ hQ' g hg

variable (τ : B →+* B) (δB : J →ₛₗ[τ] B) (θB : B)
  (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)))
  (U' : ((l' → A) × (t' → A)) ≃ₗ[A] ((l' → A) × (t' → A)))

example
    (σ : A →+* A) (D : Q →ₛₗ[σ] P) (D' : Q' →ₛₗ[σ] P')
    (hD : ∀ q, normalOriginalSourceReduction A B f l t P e (D q) = idealNormalSubmoduleDivided B J τ δB l t (finiteCoordinateAutomorphismReduction A B f l t U) (normalOriginalSourceQReduction A B f I J l t P Q e hQ hIJ q))
    (hD' : ∀ q, normalOriginalSourceReduction A B f l' t' P' e' (D' q) = idealNormalSubmoduleDivided B J τ δB l' t' (finiteCoordinateAutomorphismReduction A B f l' t' U') (normalOriginalSourceQReduction A B f I J l' t' P' Q' e' hQ' hIJ q))
    (gq : Q →ₗ[A] Q') (hcoe : ∀ q : Q, (gq q : P') = g (q : P))
    (hgD : ∀ q, g (D q) = D' (gq q)) :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f Q'
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f Q'
    letI := ringHomTensorTargetModule A B f P'
    ∀ q : LinearMap.range (ringHomTensorMap A B f Q P Q.subtype),
      ringHomTensorMap A B f P P' g (normalOriginalSourceTensorDivided A B f I J l t P Q e hQ hIJ hf τ δB U q) = normalOriginalSourceTensorDivided A B f I J l' t' P' Q' e' hQ' hIJ hf τ δB U' (normalOriginalSourceTensorHodgeMorphism A B f P P' Q Q' g hg q) :=
  normalOriginalSourceTensorMorphism_divided_square A B f I J hf hIJ l t l' t' P P' Q Q' e e' hQ hQ' g hg τ δB U U' σ D D' hD hD' gq hcoe hgD

example
    (σ : A →+* A) (F : P →ₛₗ[σ] P) (F' : P' →ₛₗ[σ] P')
    (hF : ∀ v, normalOriginalSourceReduction A B f l t P e (F v) = idealNormalFrobenius B τ θB l t (finiteCoordinateAutomorphismReduction A B f l t U) (normalOriginalSourceReduction A B f l t P e v))
    (hF' : ∀ v, normalOriginalSourceReduction A B f l' t' P' e' (F' v) = idealNormalFrobenius B τ θB l' t' (finiteCoordinateAutomorphismReduction A B f l' t' U') (normalOriginalSourceReduction A B f l' t' P' e' v))
    (hgF : ∀ v, g (F v) = F' (g v)) :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f Q'
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f Q'
    letI := ringHomTensorTargetModule A B f P'
    ∀ v : ringHomTensorCarrier A B f P,
      ringHomTensorMap A B f P P' g (normalOriginalSourceTensorFrobenius A B f l t P e τ θB U v) = normalOriginalSourceTensorFrobenius A B f l' t' P' e' τ θB U' (ringHomTensorMap A B f P P' g v) :=
  normalOriginalSourceTensorMorphism_frobenius_square A B f I J hf hIJ l t l' t' P P' Q Q' e e' hQ hQ' g hg τ θB U U' σ F F' hF hF' hgF

end VasiuICM
