import RequestProject.Reuse.IdealNormalGivenRepresentation

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (I : Ideal A) (σ : A →+* A) (l t : Type*) [Fintype t]
local notation "P" => ((l → A) × (t → A))
local notation "Q" => LinearMap.range (idealNormalInclusion A I l t)

theorem idealNormalGivenRepresentation_span
    (F1 : I →ₛₗ[σ] A) (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
    (hact : ∀ (a : I) (v : P), D (idealNormalSubmoduleScalarElement A I l t a v) = F1 a • F v)
    (hD : Submodule.span A (Set.range D) = ⊤) :
    Submodule.span A (Set.range (idealNormalGivenRepresentation A I σ l t D F)) = ⊤ := by
  classical
  apply top_unique
  rw [← hD]
  apply Submodule.span_le.mpr
  rintro _ ⟨q,rfl⟩
  obtain ⟨v,rfl⟩ := (idealNormalCoordinateEquiv A I l t).surjective q
  rw [idealNormalGivenRepresentation_divided_expansion A I σ l t F1 D F hact]
  apply Submodule.add_mem
  · exact Submodule.subset_span ⟨(v.1,0),rfl⟩
  · apply Submodule.sum_mem
    intro j hj
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨(0,Pi.single j 1),rfl⟩

end VasiuICM
