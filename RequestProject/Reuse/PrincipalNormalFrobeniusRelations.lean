import RequestProject.Reuse.PrincipalNormalFrobenius

noncomputable section
namespace VasiuICM
variable (A L T : Type*) [CommRing A] [AddCommGroup L] [Module A L]
  [AddCommGroup T] [Module A T] (E : A) (hE : IsSMulRegular T E)
  (σ : A →+* A) (Ψ : (L × T) →ₛₗ[σ] (L × T))

theorem principalNormalFrobenius_coordinate (z : L × T) :
    principalNormalFrobenius A L T E σ Ψ (principalNormalMap A L T E z) =
      σ E • Ψ z := by
  change σ E • Ψ (z.1, 0) + Ψ (0, E • z.2) = σ E • Ψ z
  rw [show ((0:L), E • z.2) = E • (0,z.2) by simp]
  rw [LinearMap.map_smulₛₗ, ← smul_add, ← map_add]
  simp

theorem principalNormalFrobenius_relation
    (q : LinearMap.range (principalNormalMap A L T E)) :
    principalNormalFrobenius A L T E σ Ψ q.val =
      σ E • principalNormalDividedMap A L T E hE σ Ψ q := by
  obtain ⟨z, hz⟩ := q.property
  have hq : principalNormalCoordinateEquiv A L T E hE z = q := Subtype.ext hz
  rw [← hq, principalNormalDividedMap_coordinate]
  exact principalNormalFrobenius_coordinate A L T E σ Ψ z

def principalNormalIdealSMul (b : A) (z : L × T) :
    LinearMap.range (principalNormalMap A L T E) :=
  ⟨(E * b) • z, ⟨((E*b) • z.1, b • z.2), by
    apply Prod.ext
    · rfl
    · exact (mul_smul E b z.2).symm⟩⟩

theorem principalNormalDividedMap_ideal_smul (b : A) (z : L × T) :
    principalNormalDividedMap A L T E hE σ Ψ
      (principalNormalIdealSMul A L T E b z) =
      σ b • principalNormalFrobenius A L T E σ Ψ z := by
  have hq : principalNormalIdealSMul A L T E b z =
      principalNormalCoordinateEquiv A L T E hE ((E*b) • z.1, b • z.2) := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact mul_smul E b z.2
  rw [hq, principalNormalDividedMap_coordinate]
  change Ψ ((E*b) • z.1, b • z.2) =
    σ b • (σ E • Ψ (z.1,0) + Ψ (0,z.2))
  rw [show ((E*b) • z.1, b • z.2) = (E*b) • (z.1,0) + b • (0,z.2) by simp]
  simp only [map_add, LinearMap.map_smulₛₗ, map_mul, smul_add, mul_smul]
  rw [smul_comm (σ E) (σ b)]

end VasiuICM
