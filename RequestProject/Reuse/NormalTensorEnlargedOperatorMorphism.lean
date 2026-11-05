import RequestProject.Reuse.NormalTensorEnlargedHodgeMorphism
import RequestProject.Reuse.NormalTensorEnlargedSemilinearTargetExt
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

theorem normalTensorEnlargedOperators_intertwine :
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
      (∀ q, (ringHomTensorMap A B f P P' g) (DT q) = DT' ((normalTensorEnlargedHodgeMorphism A B f J P P' Q Q' g hg) q)) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorAddCommGroup A B f Q'
  letI := ringHomTensorAddCommGroup A B f P'
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  letI := ringHomTensorTargetModule A B f Q'
  letI := ringHomTensorTargetModule A B f P'
  intro F F' D D' FT FT' DT DT' δ hFT hFT' hDT hDT' ha ha' hgF hgD
  have hFe : (ringHomTensorMap A B f P P' g).comp FT = FT'.comp (ringHomTensorMap A B f P P' g) := by
    apply ringHomTensorSemilinearTarget_ext_tmul_one A B f P B (ringHomTensorCarrier A B f P') τ
    intro v
    change (ringHomTensorMap A B f P P' g) (FT (ringHomTensorTmul A B f P 1 v)) = FT' ((ringHomTensorMap A B f P P' g) (ringHomTensorTmul A B f P 1 v))
    rw [hFT, ringHomTensorMap_tmul, ringHomTensorMap_tmul, hFT', hgF]
  refine ⟨fun v => LinearMap.congr_fun hFe v, ?_⟩
  have hDe : (ringHomTensorMap A B f P P' g).comp DT = DT'.comp (normalTensorEnlargedHodgeMorphism A B f J P P' Q Q' g hg) := by
    apply normalTensorEnlargedDivided_target_ext A B f J P Q B (ringHomTensorCarrier A B f P') τ
    · intro q
      change (ringHomTensorMap A B f P P' g) (DT (normalTensorEnlargedHodgeGenerator A B f J P Q q)) = DT' ((normalTensorEnlargedHodgeMorphism A B f J P P' Q Q' g hg) (normalTensorEnlargedHodgeGenerator A B f J P Q q))
      rw [hDT, ringHomTensorMap_tmul, normalTensorEnlargedHodgeMorphism_generator, hDT', hgD]
    · intro a v q hq
      change (ringHomTensorMap A B f P P' g) (DT q) = DT' ((normalTensorEnlargedHodgeMorphism A B f J P P' Q Q' g hg) q)
      have hq' : ((normalTensorEnlargedHodgeMorphism A B f J P P' Q Q' g hg) q : (ringHomTensorCarrier A B f P')) = (a:B) • (ringHomTensorMap A B f P P' g) v := by
        rw [normalTensorEnlargedHodgeMorphism_coe, hq, map_smul]
      rw [ha a v q hq, ha' a ((ringHomTensorMap A B f P P' g) v) ((normalTensorEnlargedHodgeMorphism A B f J P P' Q Q' g hg) q) hq', map_smul]
      exact congrArg (fun z => δ a • z) (LinearMap.congr_fun hFe v)
  exact fun q => LinearMap.congr_fun hDe q
end VasiuICM
set_option pp.universes true
#check @VasiuICM.normalTensorEnlargedOperators_intertwine
#print axioms VasiuICM.normalTensorEnlargedOperators_intertwine
