import RequestProject.Reuse.IdealNormalReductionLift
import RequestProject.Reuse.IdealNormalSubmoduleOperators

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
  (I : Ideal A) (J : Ideal B) (σ : A →+* A) (τ : B →+* B)
  (F1 : I →ₛₗ[σ] A) (G1 : J →ₛₗ[τ] B) (l t : Type*)

def idealNormalCoordinateReduction (iMap : I → J) (v : (l → A) × (t → I)) : (l → B) × (t → J) :=
  (fun i => f (v.1 i),fun j => iMap (v.2 j))

theorem idealNormalCoordinateReduction_inclusion (iMap : I → J)
    (hi : ∀ a : I, (iMap a : B) = f (a : A)) (v : (l → A) × (t → I)) :
    idealNormalInclusion B J l t (idealNormalCoordinateReduction A B f I J l t iMap v) =
      finiteCoordinateReduction A B f l t (idealNormalInclusion A I l t v) := by
  apply Prod.ext
  · rfl
  · funext j; exact hi (v.2 j)

theorem idealNormalDivided_reduction (iMap : I → J)
    (hσ : ∀ a, f (σ a) = τ (f a)) (hF1 : ∀ a : I, f (F1 a) = G1 (iMap a))
    (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)))
    (V : ((l → B) × (t → B)) ≃ₗ[B] ((l → B) × (t → B)))
    (hU : ∀ v, finiteCoordinateReduction A B f l t (U v) = V (finiteCoordinateReduction A B f l t v))
    (v : (l → A) × (t → I)) :
    finiteCoordinateReduction A B f l t (idealNormalDivided A I σ F1 l t U v) =
      idealNormalDivided B J τ G1 l t V (idealNormalCoordinateReduction A B f I J l t iMap v) := by
  change finiteCoordinateReduction A B f l t (U _) = V _
  rw [hU]
  apply congrArg V
  apply Prod.ext <;> funext j
  · exact hσ (v.1 j)
  · exact hF1 (v.2 j)

theorem idealNormalFrobenius_reduction (θ : A) (η : B)
    (hσ : ∀ a, f (σ a) = τ (f a)) (hθ : f θ = η)
    (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)))
    (V : ((l → B) × (t → B)) ≃ₗ[B] ((l → B) × (t → B)))
    (hU : ∀ v, finiteCoordinateReduction A B f l t (U v) = V (finiteCoordinateReduction A B f l t v))
    (v : (l → A) × (t → A)) :
    finiteCoordinateReduction A B f l t (idealNormalFrobenius A σ θ l t U v) =
      idealNormalFrobenius B τ η l t V (finiteCoordinateReduction A B f l t v) := by
  change finiteCoordinateReduction A B f l t (U _) = V _
  rw [hU]
  apply congrArg V
  apply Prod.ext <;> funext j
  · change f (θ * σ (v.1 j)) = η * τ (f (v.1 j))
    rw [map_mul,hθ,hσ]
  · exact hσ (v.2 j)

end VasiuICM
