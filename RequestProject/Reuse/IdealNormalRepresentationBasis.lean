import RequestProject.Reuse.IdealNormalRepresentationLinearization

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (σ : A →+* A) (l t : Type*) [Fintype l] [Fintype t]
local notation "P" => ((l → A) × (t → A))

/-- The exact ordinary normal automorphism is recovered on the standard product basis. -/
theorem idealNormalRepresentation_basis (U : P ≃ₗ[A] P) (c : l ⊕ t) :
    idealNormalRepresentation A σ l t U (((Pi.basisFun A l).prod (Pi.basisFun A t)) c) =
      U (((Pi.basisFun A l).prod (Pi.basisFun A t)) c) := by
  classical
  change U _ = U _
  apply congrArg U
  cases c with
  | inl i =>
    apply Prod.ext <;> funext j
    · by_cases h : j=i
      · subst j; simp [idealNormalFrobeniusCoordinates, Pi.basisFun_apply]
      · simp [idealNormalFrobeniusCoordinates, Pi.basisFun_apply, h, Ne.symm h]
    · simp [idealNormalFrobeniusCoordinates]
  | inr i =>
    apply Prod.ext <;> funext j
    · simp [idealNormalFrobeniusCoordinates]
    · by_cases h : j=i
      · subst j; simp [idealNormalFrobeniusCoordinates, Pi.basisFun_apply]
      · simp [idealNormalFrobeniusCoordinates, Pi.basisFun_apply, h, Ne.symm h]

end VasiuICM
