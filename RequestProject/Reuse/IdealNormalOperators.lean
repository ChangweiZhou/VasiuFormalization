import RequestProject.Reuse.IdealNormalCoordinates

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (I : Ideal A) (σ : A →+* A)
  (F1 : I →ₛₗ[σ] A) (θ : A) (l t : Type*)

def idealNormalDividedCoordinates : ((l → A) × (t → I)) →ₛₗ[σ] ((l → A) × (t → A)) where
  toFun z := (fun i => σ (z.1 i), fun j => F1 (z.2 j))
  map_add' z w := by
    apply Prod.ext <;> funext i
    · exact map_add σ _ _
    · exact map_add F1 _ _
  map_smul' a z := by
    apply Prod.ext <;> funext i
    · exact map_mul σ _ _
    · exact F1.map_smulₛₗ a _

def idealNormalFrobeniusCoordinates : ((l → A) × (t → A)) →ₛₗ[σ] ((l → A) × (t → A)) where
  toFun z := (fun i => θ * σ (z.1 i), fun j => σ (z.2 j))
  map_add' z w := by
    apply Prod.ext <;> funext i
    · exact (congrArg (θ * ·) (map_add σ _ _)).trans (mul_add _ _ _)
    · exact map_add σ _ _
  map_smul' a z := by
    apply Prod.ext <;> funext i
    · change θ * σ (a * z.1 i) = σ a * (θ * σ (z.1 i))
      rw [map_mul,mul_left_comm]
    · exact map_mul σ _ _

def idealNormalDivided (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A))) :
    ((l → A) × (t → I)) →ₛₗ[σ] ((l → A) × (t → A)) :=
  U.toLinearMap.comp (idealNormalDividedCoordinates A I σ F1 l t)

def idealNormalFrobenius (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A))) :
    ((l → A) × (t → A)) →ₛₗ[σ] ((l → A) × (t → A)) :=
  U.toLinearMap.comp (idealNormalFrobeniusCoordinates A σ θ l t)

theorem idealNormalOperators_ideal_action
    (hθ : ∀ a : I, σ (a : A) = θ * F1 a)
    (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)))
    (a : I) (v : (l → A) × (t → A)) :
    idealNormalDivided A I σ F1 l t U (idealNormalScalarElement A I l t a v) =
      F1 a • idealNormalFrobenius A σ θ l t U v := by
  change U _ = F1 a • U _
  rw [← U.map_smul]
  apply congrArg U
  apply Prod.ext <;> funext i
  · change σ ((a : A) * v.1 i) = F1 a * (θ * σ (v.1 i))
    rw [map_mul,hθ]
    ac_rfl
  · change F1 (v.2 i • a) = F1 a * σ (v.2 i)
    rw [F1.map_smulₛₗ,smul_eq_mul,mul_comm]

end VasiuICM
