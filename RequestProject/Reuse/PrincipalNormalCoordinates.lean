import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.LinearAlgebra.Prod

noncomputable section
namespace VasiuICM
variable (A L T : Type*) [CommRing A] [AddCommGroup L] [Module A L]
  [AddCommGroup T] [Module A T] (E : A)

def principalNormalMap : (L × T) →ₗ[A] (L × T) where
  toFun z := (z.1, E • z.2)
  map_add' z w := by simp only [Prod.fst_add, Prod.snd_add, smul_add, Prod.mk_add_mk]
  map_smul' a z := by
    change (a • z.1, E • (a • z.2)) = (a • z.1, a • (E • z.2))
    rw [smul_comm E a]

theorem principalNormalMap_injective (hE : IsSMulRegular T E) :
    Function.Injective (principalNormalMap A L T E) := by
  intro z w h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext h1 (hE h2)

def principalNormalCoordinateEquiv (hE : IsSMulRegular T E) :
    (L × T) ≃ₗ[A] LinearMap.range (principalNormalMap A L T E) :=
  LinearEquiv.ofInjective _ (principalNormalMap_injective A L T E hE)

theorem principalNormalCoordinateEquiv_apply (hE : IsSMulRegular T E) (z : L × T) :
    (principalNormalCoordinateEquiv A L T E hE z : L × T) = (z.1, E • z.2) := rfl

theorem principalNormalCoordinateEquiv_inverse (hE : IsSMulRegular T E)
    (q : LinearMap.range (principalNormalMap A L T E)) :
    ((principalNormalCoordinateEquiv A L T E hE).symm q).1 = q.val.1 ∧
      E • ((principalNormalCoordinateEquiv A L T E hE).symm q).2 = q.val.2 := by
  have h := congrArg Subtype.val
    ((principalNormalCoordinateEquiv A L T E hE).apply_symm_apply q)
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact ⟨h1, h2⟩

theorem principalNormalMap_mem_range (z : L × T) :
    z ∈ LinearMap.range (principalNormalMap A L T E) ↔ ∃ t : T, E • t = z.2 := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w.2, congrArg Prod.snd hw⟩
  · rintro ⟨t, ht⟩
    exact ⟨(z.1, t), Prod.ext rfl ht⟩

theorem principalNormalMap_injective_of_flat [Module.Flat A T] (hE : IsRegular E) :
    Function.Injective (principalNormalMap A L T E) :=
  principalNormalMap_injective A L T E (Module.Flat.isSMulRegular_of_isRegular hE)

end VasiuICM
