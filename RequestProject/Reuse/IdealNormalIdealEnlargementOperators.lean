import RequestProject.Reuse.IdealNormalIdealEnlargement

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (H I : Ideal A) (hHI : H ≤ I) (l t : Type*)

theorem idealNormalIdealInclusion_coordinate (v : (l → A) × (t → H)) :
    idealNormalIdealInclusion A H I hHI l t (idealNormalCoordinateEquiv A H l t v) =
      idealNormalCoordinateEquiv A I l t (v.1, fun j => ⟨v.2 j,hHI (v.2 j).property⟩) := by
  apply Subtype.ext
  rfl

variable (σ : A →+* A) (DH : H →ₛₗ[σ] A) (DI : I →ₛₗ[σ] A)
  (hD : ∀ z : H, DI ⟨z,hHI z.property⟩ = DH z)

include hD in
theorem idealNormalSubmoduleDivided_ideal_restriction
    (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)))
    (q : LinearMap.range (idealNormalInclusion A H l t)) :
    idealNormalSubmoduleDivided A I σ DI l t U (idealNormalIdealInclusion A H I hHI l t q) =
      idealNormalSubmoduleDivided A H σ DH l t U q := by
  obtain ⟨v,rfl⟩ := (idealNormalCoordinateEquiv A H l t).surjective q
  rw [idealNormalIdealInclusion_coordinate, idealNormalSubmoduleDivided_coordinate,
    idealNormalSubmoduleDivided_coordinate]
  change U ((fun j => σ (v.1 j)),(fun j => DI ⟨v.2 j,hHI (v.2 j).property⟩)) =
    U ((fun j => σ (v.1 j)),(fun j => DH (v.2 j)))
  apply congrArg U
  apply Prod.ext
  · rfl
  · funext j
    exact hD (v.2 j)

end VasiuICM
