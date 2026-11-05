import RequestProject.Reuse.NormalTensorEnlargedOperators
import RequestProject.Reuse.IdealNormalSubmoduleMap

noncomputable section
namespace VasiuICM
open TensorProduct
universe uA uB uL uT uP
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
  (I : Ideal A) (J : Ideal B) (l : Type uL) (t : Type uT) [Fintype l] [Fintype t]
  (P : Type uP) [AddCommGroup P] [Module A P]
  (Q : Submodule A P) (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (hIJ : I ≤ Ideal.comap f J)



def normalTensorEnlargedHodgeGenerator (q : Q) :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P)) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  exact ⟨ringHomTensorTmul A B f P 1 (q:P),
    Submodule.mem_sup_left (show ringHomTensorTmul A B f P 1 (q:P) ∈
      LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) from
      ⟨ringHomTensorTmul A B f Q 1 q,rfl⟩)⟩

theorem normalTensorEnlargedHodgeGenerator_normal (q : LinearMap.range (idealNormalInclusion A I l t)) :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    normalTensorEnlargedHodgeEquiv A B f I J l t P Q e hQ hIJ
      (normalTensorEnlargedHodgeGenerator A B f J P Q
        (normalCoordinateSubmoduleEquiv A P I l t Q e hQ q)) =
      idealNormalSubmoduleMap A B f I J l t hIJ q := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  apply Subtype.ext
  change normalOriginalSourceBaseChange A B f l t P e
    (ringHomTensorTmul A B f P 1
      (normalCoordinateSubmoduleEquiv A P I l t Q e hQ q : P)) = _
  rw [normalCoordinateSubmoduleEquiv_coe,normalOriginalSourceBaseChange_tmul,one_smul,
    normalOriginalSourceReduction, LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply]
  rfl

variable (σ : A →+* A) (τ : B →+* B) (δA : I →ₛₗ[σ] A) (δB : J →ₛₗ[τ] B)
  (θA : A) (θB : B)
  (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)))
  (iMap : I → J) (hi : ∀ a : I, (iMap a : B) = f (a:A))
  (hσ : ∀ a, f (σ a) = τ (f a))
  (hδ : ∀ a : I, f (δA a) = δB (iMap a)) (hθ : f θA = θB)
  (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
  (heD : ∀ q : LinearMap.range (idealNormalInclusion A I l t),
    e (idealNormalSubmoduleDivided A I σ δA l t U q) =
      D (normalCoordinateSubmoduleEquiv A P I l t Q e hQ q))
  (heF : ∀ v : (l → A) × (t → A),
    e (idealNormalFrobenius A σ θA l t U v) = F (e v))

include hQ hIJ hi hσ hδ heD in
theorem normalTensorEnlargedDivided_generator (q : Q) :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    normalTensorEnlargedDivided A B f I J l t P Q e hQ hIJ τ δB U
      (normalTensorEnlargedHodgeGenerator A B f J P Q q) =
      ringHomTensorTmul A B f P 1 (D q) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  obtain ⟨v,rfl⟩ := (normalCoordinateSubmoduleEquiv A P I l t Q e hQ).surjective q
  apply (normalOriginalSourceBaseChange A B f l t P e).injective
  simp only [normalTensorEnlargedDivided, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [normalTensorEnlargedHodgeGenerator_normal, ← heD, normalOriginalSourceBaseChange_tmul,
    one_smul,normalOriginalSourceReduction, LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply]
  exact (idealNormalSubmoduleMap_divided A B f I J l t σ τ δA δB hIJ iMap hi hσ hδ U v).symm

include hσ hθ heF in
theorem normalTensorArbitraryFrobenius_tmul_one (v : P) :
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f P
    normalOriginalSourceTensorFrobenius A B f l t P e τ θB U (ringHomTensorTmul A B f P 1 v) =
      ringHomTensorTmul A B f P 1 (F v) := by
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f P
  apply (normalOriginalSourceBaseChange A B f l t P e).injective
  simp only [normalOriginalSourceTensorFrobenius, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [normalOriginalSourceBaseChange_tmul,
    normalOriginalSourceBaseChange_tmul, one_smul, one_smul]
  exact (normalOriginalSource_frobenius_square A B f l t P e σ τ
    (idealNormalFrobenius A σ θA l t U)
    (idealNormalFrobenius B τ θB l t (finiteCoordinateAutomorphismReduction A B f l t U)) F heF
    (idealNormalCanonicalReduction_frobenius A B f σ τ l t θA θB hσ hθ U) v).symm

end VasiuICM
