import RequestProject.Reuse.IdealNormalFiniteDecomposition

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (I : Ideal A) (σ : A →+* A) (l t : Type*)
local notation "P" => ((l → A) × (t → A))
local notation "Q" => LinearMap.range (idealNormalInclusion A I l t)

def idealNormalLeftLift : P →ₗ[A] Q :=
  (idealNormalCoordinateEquiv A I l t).toLinearMap.comp
    ((LinearMap.inl A (l → A) (t → I)).comp (LinearMap.fst A (l → A) (t → A)))

def idealNormalRightProjection : P →ₗ[A] P :=
  (LinearMap.inr A (l → A) (t → A)).comp (LinearMap.snd A (l → A) (t → A))

def idealNormalGivenRepresentation (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P) : P →ₛₗ[σ] P :=
  D.comp (idealNormalLeftLift A I l t) + F.comp (idealNormalRightProjection A l t)

theorem idealNormalGivenRepresentation_left (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P) (v : l → A) :
    idealNormalGivenRepresentation A I σ l t D F (v,0) = D (idealNormalCoordinateEquiv A I l t (v,0)) := by
  change D _ + F 0 = _
  rw [map_zero,add_zero]
  rfl

theorem idealNormalGivenRepresentation_right (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P) (v : t → A) :
    idealNormalGivenRepresentation A I σ l t D F (0,v) = F (0,v) := by
  change D ((idealNormalCoordinateEquiv A I l t) 0) + F (0,v) = _
  rw [map_zero,map_zero,zero_add]

theorem idealNormalGivenRepresentation_divided_expansion [Fintype t] [DecidableEq t]
    (F1 : I →ₛₗ[σ] A) (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
    (hact : ∀ (a : I) (v : P), D (idealNormalSubmoduleScalarElement A I l t a v) = F1 a • F v)
    (v : (l → A) × (t → I)) :
    D (idealNormalCoordinateEquiv A I l t v) =
      idealNormalGivenRepresentation A I σ l t D F (v.1,0) +
      ∑ j : t, F1 (v.2 j) • idealNormalGivenRepresentation A I σ l t D F (0,Pi.single j 1) := by
  rw [idealNormalSubmoduleFiniteDecomposition,map_add,map_sum,idealNormalGivenRepresentation_left]
  simp_rw [hact,idealNormalGivenRepresentation_right]

end VasiuICM
