import RequestProject.Vasiu.IdealSheafModules
import RequestProject.Vasiu.IdentityDivisorModules

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace AlgebraicGeometry.Scheme.IdealSheafData
variable {X : Scheme.{u}} {I J : X.IdealSheafData}

/-- The original ideal-module inclusion lands in the larger ideal kernel.
This uses native closed-subscheme inclusion, not assumed section exactness. -/
theorem toModulesι_toSubschemeModules_eq_zero_of_le (h : I ≤ J) :
    I.toModulesι ≫ J.toSubschemeModules = 0 := by
  have happ (U : X.Opens) (s : Γ(I.toModules,U)) :
      J.subschemeι.app U (I.toModulesι.app U s) = 0 := by
    rw [← inclusion_subschemeι h,Scheme.Hom.comp_app]
    change (inclusion h).app (I.subschemeι ⁻¹ᵁ U)
      (I.subschemeι.app U (I.toModulesι.app U s)) = 0
    rw [I.subschemeι_app_toModulesι,map_zero]
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  ext s
  exact happ U.unop s

/-- Actual ideal-module map induced by I≤J. -/
def toModulesMapOfLE (h : I ≤ J) : I.toModules ⟶ J.toModules :=
  kernel.lift J.toSubschemeModules I.toModulesι
    (toModulesι_toSubschemeModules_eq_zero_of_le h)

@[reassoc (attr := simp)]
theorem toModulesMapOfLE_comp_ι (h : I ≤ J) :
    toModulesMapOfLE h ≫ J.toModulesι = I.toModulesι :=
  kernel.lift_ι _ _ _

end AlgebraicGeometry.Scheme.IdealSheafData

namespace VasiuICM.AbelianSchemeCore
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

theorem identityIdealPower_le_one (n : ℕ) : A.one.ker ^ (n+1) ≤ A.one.ker ^ (1 : ℕ) := by
  intro U
  change (A.one.ker.ideal U) ^ (n+1) ≤ (A.one.ker.ideal U) ^ (1 : ℕ)
  simpa only [pow_one] using! (Ideal.pow_le_self (I := A.one.ker.ideal U) (Nat.succ_ne_zero n))

/-- Original I^(n+1)→I^1, retaining the exact original sheaf objects whose
actual duals define L_(n+1) and L_1. Dual precomposition is the next step. -/
def identityIdealPowerToOne (n : ℕ) :
    (A.one.ker ^ (n+1)).toModules ⟶ (A.one.ker ^ (1 : ℕ)).toModules :=
  Scheme.IdealSheafData.toModulesMapOfLE (A.identityIdealPower_le_one n)

-- Avoid reassoc instance re-synthesis across native IdealSheafData power instances.
theorem identityIdealPowerToOne_comp_ι (n : ℕ) :
    A.identityIdealPowerToOne n ≫ (A.one.ker ^ (1 : ℕ)).toModulesι =
      (A.one.ker ^ (n+1)).toModulesι :=
  Scheme.IdealSheafData.toModulesMapOfLE_comp_ι _

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identityIdealPowerToOne_comp_ι
