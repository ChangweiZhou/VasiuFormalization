import RequestProject.Reuse.PrincipalNormalOperators
import RequestProject.Reuse.FrobeniusLinearizationBasis

noncomputable section
namespace VasiuICM
variable (A L T : Type*) [CommRing A] [AddCommGroup L] [Module A L]
  [AddCommGroup T] [Module A T] (E : A) (σ : A →+* A)
  (hE : IsSMulRegular T E) (O : PrincipalNormalOperators A L T E σ)

theorem principalNormalRepresentation_recover_divided :
    principalNormalDividedMap A L T E hE σ
      (principalNormalRepresentation A L T E σ hE O) = O.divided := by
  apply LinearMap.ext
  intro q
  change O.divided ((principalNormalCoordinateEquiv A L T E hE)
    ((principalNormalCoordinateEquiv A L T E hE).symm q)) = O.divided q
  rw [LinearEquiv.apply_symm_apply]

theorem principalNormalRepresentation_recover_frobenius :
    principalNormalFrobenius A L T E σ
      (principalNormalRepresentation A L T E σ hE O) = O.frobenius := by
  apply LinearMap.ext
  intro z
  let Ψ := principalNormalRepresentation A L T E σ hE O
  have ha := O.ideal_action 1 z
  rw [map_one, one_smul] at ha
  have hq : principalNormalIdealSMul A L T E 1 z =
      principalNormalCoordinateEquiv A L T E hE (E • z.1,z.2) := by
    apply Subtype.ext
    change (E*1) • z = (E • z.1,E • z.2)
    rw [mul_one]
    rfl
  rw [hq] at ha
  change Ψ (E • z.1,z.2) = O.frobenius z at ha
  change σ E • Ψ (z.1,0) + Ψ (0,z.2) = O.frobenius z
  rw [show (E • z.1,z.2) = E • (z.1, (0:T)) + (0,z.2) by simp,
    map_add, LinearMap.map_smulₛₗ] at ha
  exact ha

theorem principalNormalOperators_ext (O' : PrincipalNormalOperators A L T E σ)
    (hF : O.frobenius = O'.frobenius) (hD : O.divided = O'.divided) : O = O' := by
  cases O
  cases O'
  cases hF
  cases hD
  rfl

theorem principalNormalOperators_reconstruct :
    principalNormalOperatorsOfRepresentation A L T E σ hE
      (principalNormalRepresentation A L T E σ hE O)
      (principalNormalRepresentation_span A L T E σ hE O) = O := by
  apply principalNormalOperators_ext A L T E σ
  · exact principalNormalRepresentation_recover_frobenius A L T E σ hE O
  · exact principalNormalRepresentation_recover_divided A L T E σ hE O

variable {ι : Type*} (b : Module.Basis ι A (L × T)) [Finite ι]

def principalNormalRepresentationLinearEquiv :
    letI := ringHomTensorAddCommGroup A A σ (L × T)
    letI := ringHomTensorTargetModule A A σ (L × T)
    ringHomTensorCarrier A A σ (L × T) ≃ₗ[A] (L × T) :=
  ringHomTensorLinearizationEquiv A σ (L × T) b
    (principalNormalRepresentation A L T E σ hE O)
    (principalNormalRepresentation_span A L T E σ hE O)

theorem principalNormalRepresentationLinearEquiv_tmul (a : A) (z : L × T) :
    principalNormalRepresentationLinearEquiv A L T E σ hE O b
      (ringHomTensorTmul A A σ (L × T) a z) =
      a • O.divided (principalNormalCoordinateEquiv A L T E hE z) := rfl

end VasiuICM
