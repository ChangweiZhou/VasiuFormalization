import RequestProject.Reuse.NormalCoordinateOriginalBaseChange
import Mathlib.Algebra.Module.Submodule.Equiv

noncomputable section
namespace VasiuICM
open TensorProduct
universe uA uB uL uT uP
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
  (I : Ideal A) (J : Ideal B) (l : Type uL) (t : Type uT) [Fintype l] [Fintype t]
  (P : Type uP) [AddCommGroup P] [Module B P]
  (Q : Submodule B P) (e : ((l → B) × (t → B)) ≃ₗ[B] P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion B J l t))
  (hIJ : Ideal.comap f J = I) (hf : Function.Surjective f)

include hQ hIJ hf

theorem normalCoordinateOriginalTensorHodge_image :
    letI := ringHomTensorAddCommGroup A B f (LinearMap.range (idealNormalInclusion A I l t))
    letI := ringHomTensorAddCommGroup A B f ((l → A) × (t → A))
    letI := ringHomTensorTargetModule A B f (LinearMap.range (idealNormalInclusion A I l t))
    letI := ringHomTensorTargetModule A B f ((l → A) × (t → A))
    (LinearMap.range (ringHomTensorMap A B f (LinearMap.range (idealNormalInclusion A I l t)) ((l → A) × (t → A)) (LinearMap.range (idealNormalInclusion A I l t)).subtype)).map (normalCoordinateOriginalBaseChange A B f l t P e).toLinearMap = Q := by
  letI := ringHomTensorAddCommGroup A B f (LinearMap.range (idealNormalInclusion A I l t))
  letI := ringHomTensorAddCommGroup A B f ((l → A) × (t → A))
  letI := ringHomTensorTargetModule A B f (LinearMap.range (idealNormalInclusion A I l t))
  letI := ringHomTensorTargetModule A B f ((l → A) × (t → A))
  apply le_antisymm
  · intro v hv
    rcases Submodule.mem_map.mp hv with ⟨x, hx, hxe⟩
    rcases hx with ⟨z, rfl⟩
    subst v
    clear hv
    letI := f.toAlgebra
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]; exact Submodule.zero_mem _
    | tmul b q =>
      change normalCoordinateOriginalBaseChange A B f l t P e
        (ringHomTensorMap A B f (LinearMap.range (idealNormalInclusion A I l t)) ((l → A) × (t → A)) (LinearMap.range (idealNormalInclusion A I l t)).subtype
          (ringHomTensorTmul A B f (LinearMap.range (idealNormalInclusion A I l t)) b q)) ∈ Q
      rw [ringHomTensorMap_tmul, normalCoordinateOriginalBaseChange_tmul]
      exact Submodule.smul_mem _ b (normalCoordinateOriginalQReduction A B f I J l t P Q e hQ hIJ q).property
    | add z w hz hw =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ hz hw
  · intro v hv
    obtain ⟨q, hq⟩ := normalCoordinateOriginalQReduction_surjective
      A B f I J l t P Q e hQ hIJ hf ⟨v,hv⟩
    apply Submodule.mem_map.mpr
    refine ⟨ringHomTensorTmul A B f ((l → A) × (t → A)) 1 (q:((l → A) × (t → A))), ?_, ?_⟩
    · exact ⟨ringHomTensorTmul A B f (LinearMap.range (idealNormalInclusion A I l t)) 1 q, rfl⟩
    · change normalCoordinateOriginalBaseChange A B f l t P e (ringHomTensorTmul A B f ((l → A) × (t → A)) 1 (q:((l → A) × (t → A)))) = v
      rw [normalCoordinateOriginalBaseChange_tmul, one_smul]
      exact congrArg Subtype.val hq

def normalCoordinateOriginalTensorHodgeEquiv :
    letI := ringHomTensorAddCommGroup A B f (LinearMap.range (idealNormalInclusion A I l t))
    letI := ringHomTensorAddCommGroup A B f ((l → A) × (t → A))
    letI := ringHomTensorTargetModule A B f (LinearMap.range (idealNormalInclusion A I l t))
    letI := ringHomTensorTargetModule A B f ((l → A) × (t → A))
    (LinearMap.range (ringHomTensorMap A B f (LinearMap.range (idealNormalInclusion A I l t)) ((l → A) × (t → A)) (LinearMap.range (idealNormalInclusion A I l t)).subtype)) ≃ₗ[B] Q := by
  letI := ringHomTensorAddCommGroup A B f (LinearMap.range (idealNormalInclusion A I l t))
  letI := ringHomTensorAddCommGroup A B f ((l → A) × (t → A))
  letI := ringHomTensorTargetModule A B f (LinearMap.range (idealNormalInclusion A I l t))
  letI := ringHomTensorTargetModule A B f ((l → A) × (t → A))
  exact (normalCoordinateOriginalBaseChange A B f l t P e).ofSubmodules _ _ (normalCoordinateOriginalTensorHodge_image A B f I J l t P Q e hQ hIJ hf)

theorem normalCoordinateOriginalTensorHodgeEquiv_coe :
    letI := ringHomTensorAddCommGroup A B f (LinearMap.range (idealNormalInclusion A I l t))
    letI := ringHomTensorAddCommGroup A B f ((l → A) × (t → A))
    letI := ringHomTensorTargetModule A B f (LinearMap.range (idealNormalInclusion A I l t))
    letI := ringHomTensorTargetModule A B f ((l → A) × (t → A))
    ∀ q : LinearMap.range (ringHomTensorMap A B f (LinearMap.range (idealNormalInclusion A I l t)) ((l → A) × (t → A)) (LinearMap.range (idealNormalInclusion A I l t)).subtype),
      ((normalCoordinateOriginalTensorHodgeEquiv A B f I J l t P Q e hQ hIJ hf q : Q) : P) =
        normalCoordinateOriginalBaseChange A B f l t P e (q : ringHomTensorCarrier A B f ((l → A) × (t → A))) := by
  letI := ringHomTensorAddCommGroup A B f (LinearMap.range (idealNormalInclusion A I l t))
  letI := ringHomTensorAddCommGroup A B f ((l → A) × (t → A))
  letI := ringHomTensorTargetModule A B f (LinearMap.range (idealNormalInclusion A I l t))
  letI := ringHomTensorTargetModule A B f ((l → A) × (t → A))
  intro q
  rfl

theorem normalCoordinateOriginalTensorHodgeEquiv_tmul_one :
    letI := ringHomTensorAddCommGroup A B f (LinearMap.range (idealNormalInclusion A I l t))
    letI := ringHomTensorAddCommGroup A B f ((l → A) × (t → A))
    letI := ringHomTensorTargetModule A B f (LinearMap.range (idealNormalInclusion A I l t))
    letI := ringHomTensorTargetModule A B f ((l → A) × (t → A))
    ∀ q : (LinearMap.range (idealNormalInclusion A I l t)),
      normalCoordinateOriginalTensorHodgeEquiv A B f I J l t P Q e hQ hIJ hf
        ⟨ringHomTensorTmul A B f ((l → A) × (t → A)) 1 (q:((l → A) × (t → A))),
          ⟨ringHomTensorTmul A B f (LinearMap.range (idealNormalInclusion A I l t)) 1 q, rfl⟩⟩ =
        normalCoordinateOriginalQReduction A B f I J l t P Q e hQ hIJ q := by
  letI := ringHomTensorAddCommGroup A B f (LinearMap.range (idealNormalInclusion A I l t))
  letI := ringHomTensorAddCommGroup A B f ((l → A) × (t → A))
  letI := ringHomTensorTargetModule A B f (LinearMap.range (idealNormalInclusion A I l t))
  letI := ringHomTensorTargetModule A B f ((l → A) × (t → A))
  intro q
  apply Subtype.ext
  change normalCoordinateOriginalBaseChange A B f l t P e (ringHomTensorTmul A B f ((l → A) × (t → A)) 1 (q:((l → A) × (t → A)))) =
    normalCoordinateOriginalReduction A B f l t P e (q:((l → A) × (t → A)))
  rw [normalCoordinateOriginalBaseChange_tmul, one_smul]

end VasiuICM
