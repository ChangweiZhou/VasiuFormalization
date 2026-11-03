import RequestProject.Reuse.IdealNormalGivenRepresentation

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (I : Ideal A) (σ : A →+* A) (l t : Type*) (N : Type*) [AddCommGroup N] [Module A N]
local notation "P" => ((l → A) × (t → A))
local notation "Q" => LinearMap.range (idealNormalInclusion A I l t)

def idealNormalTargetRepresentation (D : Q →ₛₗ[σ] N) (F : P →ₛₗ[σ] N) : P →ₛₗ[σ] N :=
  D.comp (idealNormalLeftLift A I l t) + F.comp (idealNormalRightProjection A l t)

theorem idealNormalTargetRepresentation_left (D : Q →ₛₗ[σ] N) (F : P →ₛₗ[σ] N) (v : l → A) :
    idealNormalTargetRepresentation A I σ l t N D F (v,0) = D (idealNormalCoordinateEquiv A I l t (v,0)) := by
  change D _ + F 0 = _
  rw [map_zero,add_zero]
  rfl

theorem idealNormalTargetRepresentation_right (D : Q →ₛₗ[σ] N) (F : P →ₛₗ[σ] N) (v : t → A) :
    idealNormalTargetRepresentation A I σ l t N D F (0,v) = F (0,v) := by
  change D ((idealNormalCoordinateEquiv A I l t) 0) + F (0,v) = _
  rw [map_zero,map_zero,zero_add]

theorem idealNormalTargetRepresentation_divided_expansion [Fintype t] [DecidableEq t]
    (F1 : I →ₛₗ[σ] A) (D : Q →ₛₗ[σ] N) (F : P →ₛₗ[σ] N)
    (hact : ∀ (a : I) (v : P), D (idealNormalSubmoduleScalarElement A I l t a v) = F1 a • F v)
    (v : (l → A) × (t → I)) :
    D (idealNormalCoordinateEquiv A I l t v) =
      idealNormalTargetRepresentation A I σ l t N D F (v.1,0) +
      ∑ j : t, F1 (v.2 j) • idealNormalTargetRepresentation A I σ l t N D F (0,Pi.single j 1) := by
  rw [idealNormalSubmoduleFiniteDecomposition,map_add,map_sum,idealNormalTargetRepresentation_left]
  simp_rw [hact,idealNormalTargetRepresentation_right]

end VasiuICM
