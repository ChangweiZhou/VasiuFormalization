import RequestProject.Reuse.IdealNormalGivenLinearization
import RequestProject.Reuse.IdealNormalRepresentationLinearization

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (I : Ideal A) (σ : A →+* A) (l t : Type*) [Fintype l] [Fintype t]
local notation "P" => ((l → A) × (t → A))
local notation "Q" => LinearMap.range (idealNormalInclusion A I l t)
variable (F1 : I →ₛₗ[σ] A) (D : (LinearMap.range (idealNormalInclusion A I l t)) →ₛₗ[σ] ((l → A) × (t → A))) (F : ((l → A) × (t → A)) →ₛₗ[σ] ((l → A) × (t → A)))
  (hact : ∀ (a : I) (v : ((l → A) × (t → A))), D (idealNormalSubmoduleScalarElement A I l t a v) = F1 a • F v)
  (hD : Submodule.span A (Set.range D) = ⊤)

theorem idealNormalGivenAutomorphism_representation :
    idealNormalRepresentation A σ l t (idealNormalGivenAutomorphism A I σ l t F1 D F hact hD) =
      idealNormalGivenRepresentation A I σ l t D F := by
  classical
  let b := (Pi.basisFun A l).prod (Pi.basisFun A t)
  apply b.ext
  intro i
  rw [← idealNormalGivenAutomorphism_basis A I σ l t F1 D F hact hD i]
  change (idealNormalGivenAutomorphism A I σ l t F1 D F hact hD) _ =
    (idealNormalGivenAutomorphism A I σ l t F1 D F hact hD) _
  apply congrArg (idealNormalGivenAutomorphism A I σ l t F1 D F hact hD)
  cases i with
  | inl i =>
      apply Prod.ext <;> funext j
      · by_cases h : j=i
        · subst j; simp [idealNormalFrobeniusCoordinates,b,Pi.basisFun_apply]
        · simp [idealNormalFrobeniusCoordinates,b,Pi.basisFun_apply,h,Ne.symm h]
      · simp [idealNormalFrobeniusCoordinates,b]
  | inr i =>
      apply Prod.ext <;> funext j
      · simp [idealNormalFrobeniusCoordinates,b]
      · by_cases h : j=i
        · subst j; simp [idealNormalFrobeniusCoordinates,b,Pi.basisFun_apply]
        · simp [idealNormalFrobeniusCoordinates,b,Pi.basisFun_apply,h,Ne.symm h]

end VasiuICM
