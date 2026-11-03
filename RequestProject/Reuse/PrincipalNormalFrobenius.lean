import RequestProject.Reuse.PrincipalNormalCoordinates

noncomputable section
namespace VasiuICM
variable (A L T : Type*) [CommRing A] [AddCommGroup L] [Module A L]
  [AddCommGroup T] [Module A T] (E : A) (hE : IsSMulRegular T E)
  (σ : A →+* A) (Ψ : (L × T) →ₛₗ[σ] (L × T))

def principalNormalDividedMap :
    LinearMap.range (principalNormalMap A L T E) →ₛₗ[σ] (L × T) :=
  Ψ.comp (principalNormalCoordinateEquiv A L T E hE).symm.toLinearMap

theorem principalNormalDividedMap_coordinate (z : L × T) :
    principalNormalDividedMap A L T E hE σ Ψ
      (principalNormalCoordinateEquiv A L T E hE z) = Ψ z := by
  simp only [principalNormalDividedMap, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

def principalNormalFrobenius : (L × T) →ₛₗ[σ] (L × T) where
  toFun z := σ E • Ψ (z.1, 0) + Ψ (0, z.2)
  map_add' z w := by
    rw [show (z + w).1 = z.1 + w.1 from rfl,
      show (z + w).2 = z.2 + w.2 from rfl]
    rw [show (z.1 + w.1, (0:T)) = (z.1,0) + (w.1,0) by simp,
      show ((0:L), z.2 + w.2) = (0,z.2) + (0,w.2) by simp]
    simp only [map_add, smul_add]
    abel
  map_smul' a z := by
    change σ E • Ψ (a • z.1, 0) + Ψ (0, a • z.2) =
      σ a • (σ E • Ψ (z.1,0) + Ψ (0,z.2))
    rw [show (a • z.1, (0:T)) = a • (z.1,0) by simp,
      show ((0:L), a • z.2) = a • (0,z.2) by simp]
    simp only [LinearMap.map_smulₛₗ, smul_add]
    rw [smul_comm (σ E) (σ a)]

theorem principalNormalDividedMap_range :
    Set.range (principalNormalDividedMap A L T E hE σ Ψ) = Set.range Ψ := by
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨(principalNormalCoordinateEquiv A L T E hE).symm q, rfl⟩
  · rintro ⟨w, rfl⟩
    exact ⟨principalNormalCoordinateEquiv A L T E hE w,
      principalNormalDividedMap_coordinate A L T E hE σ Ψ w⟩

theorem principalNormalDividedMap_span
    (hΨ : Submodule.span A (Set.range Ψ) = ⊤) :
    Submodule.span A (Set.range (principalNormalDividedMap A L T E hE σ Ψ)) = ⊤ := by
  rw [principalNormalDividedMap_range, hΨ]

end VasiuICM
