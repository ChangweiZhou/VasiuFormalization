import RequestProject.Reuse.IdealNormalOperators
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.StdBasis

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (I : Ideal A) (σ : A →+* A)
  (F1 : I →ₛₗ[σ] A) (l t : Type*) [Fintype l] [Fintype t]

theorem idealNormalDivided_span_range (e : I) (he : F1 e = 1)
    (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A))) :
    Submodule.span A (Set.range (idealNormalDivided A I σ F1 l t U)) = ⊤ := by
  classical
  let b := ((Pi.basisFun A l).prod (Pi.basisFun A t)).map U
  apply top_unique
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply Submodule.subset_span
  cases i with
  | inl i =>
      refine ⟨(Pi.single i 1,0), ?_⟩
      change U _ = U _
      apply congrArg U
      apply Prod.ext <;> funext j
      · by_cases h : j=i
        · subst j; simp [idealNormalDividedCoordinates,Pi.basisFun_apply,Module.Basis.prod_apply]
        · simp [idealNormalDividedCoordinates,Pi.basisFun_apply,Module.Basis.prod_apply,h,Ne.symm h]
      · simp [idealNormalDividedCoordinates,Module.Basis.prod_apply]
  | inr i =>
      refine ⟨(0,Pi.single i e), ?_⟩
      change U _ = U _
      apply congrArg U
      apply Prod.ext <;> funext j
      · simp [idealNormalDividedCoordinates,Module.Basis.prod_apply]
      · by_cases h : j=i
        · subst j; simp [idealNormalDividedCoordinates,Pi.basisFun_apply,Module.Basis.prod_apply,he]
        · simp [idealNormalDividedCoordinates,Pi.basisFun_apply,Module.Basis.prod_apply,h,Ne.symm h]

end VasiuICM
