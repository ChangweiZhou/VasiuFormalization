import RequestProject.Reuse.NormalOriginalSourceTensorMorphismIntertwining
import RequestProject.Reuse.NormalOriginalSourceTensorHodgeMorphism
import RequestProject.Reuse.NormalOriginalSourceTensorHodgeCompatibility
import RequestProject.Reuse.NormalOriginalSourceMorphismSquares

noncomputable section
namespace VasiuICM
universe uA uB uL uT uL2 uT2 uP uP2
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
  (I : Ideal A) (J : Ideal B) (hf : Function.Surjective f) (hIJ : Ideal.comap f J = I)
  (l : Type uL) (t : Type uT) (l' : Type uL2) (t' : Type uT2)
  [Fintype l] [Fintype t] [Fintype l'] [Fintype t']
  (P : Type uP) (P' : Type uP2)
  [AddCommGroup P] [Module A P] [AddCommGroup P'] [Module A P']
  (Q : Submodule A P) (Q' : Submodule A P')
  (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (e' : ((l' → A) × (t' → A)) ≃ₗ[A] P')
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (hQ' : Q'.comap e'.toLinearMap = LinearMap.range (idealNormalInclusion A I l' t'))
  (g : P →ₗ[A] P') (hg : ∀ q : Q, g (q : P) ∈ Q')

include hQ hQ' hf hIJ hg

theorem normalOriginalSourceTensorHodgeMorphism_intertwining :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f Q'
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f Q'
    letI := ringHomTensorTargetModule A B f P'
    ∀ q : LinearMap.range (ringHomTensorMap A B f Q P Q.subtype),
      normalOriginalSourceTensorHodgeEquiv A B f I J l' t' P' Q' e' hQ' hIJ hf (normalOriginalSourceTensorHodgeMorphism A B f P P' Q Q' g hg q) = normalOriginalSourceQMorphismReduction A B f I J hf hIJ l t l' t' P P' Q Q' e e' hQ hQ' g hg (normalOriginalSourceTensorHodgeEquiv A B f I J l t P Q e hQ hIJ hf q) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorAddCommGroup A B f Q'
  letI := ringHomTensorAddCommGroup A B f P'
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  letI := ringHomTensorTargetModule A B f Q'
  letI := ringHomTensorTargetModule A B f P'
  intro q
  apply Subtype.ext
  simp only [normalOriginalSourceTensorHodgeEquiv_coe,
    normalOriginalSourceTensorHodgeMorphism_coe, normalOriginalSourceQMorphismReduction_coe]
  exact normalOriginalSourceTensorMap_intertwining A B f l t l' t' P P' e e' g q

variable (τ : B →+* B) (δB : J →ₛₗ[τ] B) (θB : B)
  (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)))
  (U' : ((l' → A) × (t' → A)) ≃ₗ[A] ((l' → A) × (t' → A)))

theorem normalOriginalSourceTensorMorphism_divided_square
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
      ringHomTensorMap A B f P P' g (normalOriginalSourceTensorDivided A B f I J l t P Q e hQ hIJ hf τ δB U q) = normalOriginalSourceTensorDivided A B f I J l' t' P' Q' e' hQ' hIJ hf τ δB U' (normalOriginalSourceTensorHodgeMorphism A B f P P' Q Q' g hg q) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorAddCommGroup A B f Q'
  letI := ringHomTensorAddCommGroup A B f P'
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  letI := ringHomTensorTargetModule A B f Q'
  letI := ringHomTensorTargetModule A B f P'
  intro q
  apply (normalOriginalSourceBaseChange A B f l' t' P' e').injective
  rw [normalOriginalSourceTensorMap_intertwining A B f l t l' t' P P' e e' g]
  simp only [normalOriginalSourceTensorDivided, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [normalOriginalSourceTensorHodgeMorphism_intertwining A B f I J hf hIJ l t l' t' P P' Q Q' e e' hQ hQ' g hg]
  exact normalOriginalSourceMorphismReduction_divided_square A B f I J hf hIJ l t l' t' P P' Q Q' e e' hQ hQ' g hg
    σ τ D D' (idealNormalSubmoduleDivided B J τ δB l t (finiteCoordinateAutomorphismReduction A B f l t U)) (idealNormalSubmoduleDivided B J τ δB l' t' (finiteCoordinateAutomorphismReduction A B f l' t' U')) hD hD' gq hcoe hgD (normalOriginalSourceTensorHodgeEquiv A B f I J l t P Q e hQ hIJ hf q)

theorem normalOriginalSourceTensorMorphism_frobenius_square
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
      ringHomTensorMap A B f P P' g (normalOriginalSourceTensorFrobenius A B f l t P e τ θB U v) = normalOriginalSourceTensorFrobenius A B f l' t' P' e' τ θB U' (ringHomTensorMap A B f P P' g v) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorAddCommGroup A B f Q'
  letI := ringHomTensorAddCommGroup A B f P'
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  letI := ringHomTensorTargetModule A B f Q'
  letI := ringHomTensorTargetModule A B f P'
  intro v
  apply (normalOriginalSourceBaseChange A B f l' t' P' e').injective
  rw [normalOriginalSourceTensorMap_intertwining A B f l t l' t' P P' e e' g]
  simp only [normalOriginalSourceTensorFrobenius, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [normalOriginalSourceTensorMap_intertwining A B f l t l' t' P P' e e' g]
  exact normalOriginalSourceMorphismReduction_frobenius_square
    A B f hf l t l' t' P P' e e' g σ τ F F' (idealNormalFrobenius B τ θB l t (finiteCoordinateAutomorphismReduction A B f l t U)) (idealNormalFrobenius B τ θB l' t' (finiteCoordinateAutomorphismReduction A B f l' t' U')) hF hF' hgF (normalOriginalSourceBaseChange A B f l t P e v)

end VasiuICM
