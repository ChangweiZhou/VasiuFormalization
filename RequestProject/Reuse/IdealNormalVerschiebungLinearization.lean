import RequestProject.Reuse.IdealNormalRepresentationLinearization
import RequestProject.Reuse.ScalarExtensionLinearization
import RequestProject.Reuse.RingHomTensorSemilinearTargetExt
noncomputable section
namespace VasiuICM
universe uA ul ut
variable (A : Type uA) [CommRing A] (σ : A →+* A)
  (l : Type ul) (t : Type ut) [Fintype l] [Fintype t]
local notation "P" => ((l → A) × (t → A))

def idealNormalRightScale (θ : A) : P →ₗ[A] P where
  toFun v := (v.1, θ • v.2)
  map_add' v w := by simp only [Prod.fst_add, Prod.snd_add, smul_add, Prod.mk_add_mk]
  map_smul' a v := by
    apply Prod.ext
    · rfl
    · exact smul_comm θ a v.2

def idealNormalLeftScale (θ : A) : P →ₗ[A] P where
  toFun v := (θ • v.1, v.2)
  map_add' v w := by simp only [Prod.fst_add, Prod.snd_add, smul_add, Prod.mk_add_mk]
  map_smul' a v := by
    apply Prod.ext
    · exact smul_comm θ a v.1
    · rfl

/-- Frobenius-twisted tensor coordinates, with no inverse to Frobenius required. -/
def idealNormalTwistedCoordinates :
    letI := ringHomTensorAddCommGroup A A σ P
    letI := ringHomTensorTargetModule A A σ P
    ringHomTensorCarrier A A σ P ≃ₗ[A] P :=
  idealNormalRepresentationLinearization A σ l t (LinearEquiv.refl A P)

theorem idealNormalTwistedCoordinates_tmul (a : A) (v : P) :
    idealNormalTwistedCoordinates A σ l t (ringHomTensorTmul A A σ P a v) =
      a • (fun i => σ (v.1 i), fun j => σ (v.2 j)) := by
  change a • (fun i => 1 * σ (v.1 i), fun j => σ (v.2 j)) = _
  simp only [one_mul]

def idealNormalVerschiebungLinearization (θ : A) (U : P ≃ₗ[A] P) :
    letI := ringHomTensorAddCommGroup A A σ P
    letI := ringHomTensorTargetModule A A σ P
    P →ₗ[A] ringHomTensorCarrier A A σ P := by
  letI := ringHomTensorAddCommGroup A A σ P
  letI := ringHomTensorTargetModule A A σ P
  exact (idealNormalTwistedCoordinates A σ l t).symm.toLinearMap.comp
    ((idealNormalRightScale A l t θ).comp U.symm.toLinearMap)

theorem idealNormalVerschiebungLinearization_normal (θ : A) (U : P ≃ₗ[A] P) (v : P) :
    letI := ringHomTensorAddCommGroup A A σ P
    letI := ringHomTensorTargetModule A A σ P
    idealNormalVerschiebungLinearization A σ l t θ U (U v) =
      (idealNormalTwistedCoordinates A σ l t).symm (v.1, θ • v.2) := by
  letI := ringHomTensorAddCommGroup A A σ P
  letI := ringHomTensorTargetModule A A σ P
  change (idealNormalTwistedCoordinates A σ l t).symm
    (idealNormalRightScale A l t θ (U.symm (U v))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem idealNormalVerschiebungLinearization_frobenius (θ : A) (U : P ≃ₗ[A] P) (a : A) (v : P) :
    letI := ringHomTensorAddCommGroup A A σ P
    letI := ringHomTensorTargetModule A A σ P
    idealNormalVerschiebungLinearization A σ l t θ U
      (a • idealNormalFrobenius A σ θ l t U v) =
        θ • ringHomTensorTmul A A σ P a v := by
  letI := ringHomTensorAddCommGroup A A σ P
  letI := ringHomTensorTargetModule A A σ P
  rw [map_smul]
  apply (idealNormalTwistedCoordinates A σ l t).injective
  rw [map_smul, map_smul, idealNormalTwistedCoordinates_tmul]
  change a • (idealNormalTwistedCoordinates A σ l t)
    ((idealNormalTwistedCoordinates A σ l t).symm
      (idealNormalRightScale A l t θ (U.symm (U _)))) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  apply Prod.ext <;> funext i <;>
    simp [idealNormalRightScale, idealNormalFrobeniusCoordinates, smul_eq_mul, mul_left_comm]

theorem idealNormalFrobeniusLinearization_coordinates (θ : A) (U : P ≃ₗ[A] P) :
    letI := ringHomTensorAddCommGroup A A σ P
    letI := ringHomTensorTargetModule A A σ P
    ∀ z : ringHomTensorCarrier A A σ P,
      ringHomTensorLinearization A A σ P P (idealNormalFrobenius A σ θ l t U) z =
        U (idealNormalLeftScale A l t θ (idealNormalTwistedCoordinates A σ l t z)) := by
  letI := ringHomTensorAddCommGroup A A σ P
  letI := ringHomTensorTargetModule A A σ P
  have hh : ringHomTensorLinearization A A σ P P (idealNormalFrobenius A σ θ l t U) =
      U.toLinearMap.comp ((idealNormalLeftScale A l t θ).comp
        (idealNormalTwistedCoordinates A σ l t).toLinearMap) := by
    apply ringHomTensorSemilinearTarget_ext_tmul_one A A σ P A P (RingHom.id A)
    intro v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      ringHomTensorLinearization_tmul, idealNormalTwistedCoordinates_tmul, one_smul]
    rfl
  intro z
  exact congrArg (fun h => h z) hh

theorem idealNormalFrobeniusLinearization_comp_verschiebung (θ : A) (U : P ≃ₗ[A] P) (x : P) :
    ringHomTensorLinearization A A σ P P (idealNormalFrobenius A σ θ l t U)
      (idealNormalVerschiebungLinearization A σ l t θ U x) = θ • x := by
  letI := ringHomTensorAddCommGroup A A σ P
  letI := ringHomTensorTargetModule A A σ P
  rw [idealNormalFrobeniusLinearization_coordinates]
  change U (idealNormalLeftScale A l t θ
    ((idealNormalTwistedCoordinates A σ l t)
      ((idealNormalTwistedCoordinates A σ l t).symm
        (idealNormalRightScale A l t θ (U.symm x))))) = _
  rw [LinearEquiv.apply_symm_apply]
  have hc : idealNormalLeftScale A l t θ (idealNormalRightScale A l t θ (U.symm x)) = θ • U.symm x := rfl
  rw [hc, U.map_smul, LinearEquiv.apply_symm_apply]

theorem idealNormalVerschiebungLinearization_comp_frobenius (θ : A) (U : P ≃ₗ[A] P) :
    letI := ringHomTensorAddCommGroup A A σ P
    letI := ringHomTensorTargetModule A A σ P
    ∀ z : ringHomTensorCarrier A A σ P,
      idealNormalVerschiebungLinearization A σ l t θ U
        (ringHomTensorLinearization A A σ P P (idealNormalFrobenius A σ θ l t U) z) = θ • z := by
  letI := ringHomTensorAddCommGroup A A σ P
  letI := ringHomTensorTargetModule A A σ P
  have hh : (idealNormalVerschiebungLinearization A σ l t θ U).comp
      (ringHomTensorLinearization A A σ P P (idealNormalFrobenius A σ θ l t U)) =
      θ • (LinearMap.id : ringHomTensorCarrier A A σ P →ₗ[A] ringHomTensorCarrier A A σ P) := by
    apply ringHomTensorSemilinearTarget_ext_tmul_one A A σ P A
      (ringHomTensorCarrier A A σ P) (RingHom.id A)
    intro v
    simp only [LinearMap.comp_apply, ringHomTensorLinearization_tmul,
      LinearMap.smul_apply, LinearMap.id_apply]
    exact idealNormalVerschiebungLinearization_frobenius A σ l t θ U 1 v
  intro z
  exact congrArg (fun h => h z) hh

variable (I : Ideal A) (F1 : I →ₛₗ[σ] A)

theorem idealNormalVerschiebungLinearization_divided (θ : A)
    (hθ : ∀ a : I, σ (a : A) = θ * F1 a)
    (U : P ≃ₗ[A] P) (a : A) (v : (l → A) × (t → I)) :
    letI := ringHomTensorAddCommGroup A A σ P
    letI := ringHomTensorTargetModule A A σ P
    idealNormalVerschiebungLinearization A σ l t θ U
      (a • idealNormalDivided A I σ F1 l t U v) =
        ringHomTensorTmul A A σ P a (idealNormalInclusion A I l t v) := by
  letI := ringHomTensorAddCommGroup A A σ P
  letI := ringHomTensorTargetModule A A σ P
  rw [map_smul]
  apply (idealNormalTwistedCoordinates A σ l t).injective
  rw [map_smul, idealNormalTwistedCoordinates_tmul]
  change a • (idealNormalTwistedCoordinates A σ l t)
    ((idealNormalTwistedCoordinates A σ l t).symm
      (idealNormalRightScale A l t θ (U.symm (U _)))) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  congr 1
  apply Prod.ext <;> funext i
  · rfl
  · exact (hθ (v.2 i)).symm

end VasiuICM
set_option pp.universes true
#check @VasiuICM.idealNormalRightScale
#print axioms VasiuICM.idealNormalRightScale
#check @VasiuICM.idealNormalLeftScale
#print axioms VasiuICM.idealNormalLeftScale
#check @VasiuICM.idealNormalTwistedCoordinates
#print axioms VasiuICM.idealNormalTwistedCoordinates
#check @VasiuICM.idealNormalTwistedCoordinates_tmul
#print axioms VasiuICM.idealNormalTwistedCoordinates_tmul
#check @VasiuICM.idealNormalVerschiebungLinearization
#print axioms VasiuICM.idealNormalVerschiebungLinearization
#check @VasiuICM.idealNormalVerschiebungLinearization_normal
#print axioms VasiuICM.idealNormalVerschiebungLinearization_normal
#check @VasiuICM.idealNormalVerschiebungLinearization_frobenius
#print axioms VasiuICM.idealNormalVerschiebungLinearization_frobenius
#check @VasiuICM.idealNormalVerschiebungLinearization_divided
#print axioms VasiuICM.idealNormalVerschiebungLinearization_divided
#check @VasiuICM.idealNormalFrobeniusLinearization_coordinates
#print axioms VasiuICM.idealNormalFrobeniusLinearization_coordinates
#check @VasiuICM.idealNormalFrobeniusLinearization_comp_verschiebung
#print axioms VasiuICM.idealNormalFrobeniusLinearization_comp_verschiebung
#check @VasiuICM.idealNormalVerschiebungLinearization_comp_frobenius
#print axioms VasiuICM.idealNormalVerschiebungLinearization_comp_frobenius
