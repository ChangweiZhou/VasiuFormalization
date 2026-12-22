import RequestProject.Vasiu.OriginalDivisorPoleOrderMap

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual order-filtration maps between ANY two pole
orders. The existing special map only had source order one. No quotient rank,
compatible basis or multiplication is assumed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

theorem identityIdealPower_antitone {m n : ℕ} (h : m ≤ n) :
    A.one.ker ^ n ≤ A.one.ker ^ m := by
  intro U
  exact Ideal.pow_le_pow_right h

def identityIdealPowerOrderMap {m n : ℕ} (h : m ≤ n) :
    (A.one.ker ^ n).toModules ⟶ (A.one.ker ^ m).toModules :=
  Scheme.IdealSheafData.toModulesMapOfLE (A.identityIdealPower_antitone h)

@[reassoc (attr := simp)] theorem identityIdealPowerOrderMap_comp_ι {m n : ℕ} (h : m ≤ n) :
    A.identityIdealPowerOrderMap h ≫ (A.one.ker ^ m).toModulesι =
      (A.one.ker ^ n).toModulesι :=
  Scheme.IdealSheafData.toModulesMapOfLE_comp_ι _

def identityDivisorOrderMap {m n : ℕ} (h : m ≤ n) :
    A.identityDivisorModule m ⟶ A.identityDivisorModule n :=
  localHomPrecompose (A.identityIdealPowerOrderMap h)

@[reassoc (attr := simp)] theorem unitToIdentityDivisor_comp_orderMap
    {m n : ℕ} (h : m ≤ n) :
    A.unitToIdentityDivisor m ≫ A.identityDivisorOrderMap h =
      A.unitToIdentityDivisor n := by
  change unitToLocalHom (A.one.ker ^ m).toModulesι ≫
    localHomPrecompose (A.identityIdealPowerOrderMap h) =
    unitToLocalHom (A.one.ker ^ n).toModulesι
  rw [unitToLocalHom_comp_precompose,A.identityIdealPowerOrderMap_comp_ι]

/-- The actual filtration maps compose, not merely their dimensions. -/
theorem identityDivisorOrderMap_trans {l m n : ℕ} (h : l ≤ m) (h' : m ≤ n) :
    A.identityDivisorOrderMap h ≫ A.identityDivisorOrderMap h' =
      A.identityDivisorOrderMap (h.trans h') := by
  have he : A.identityIdealPowerOrderMap h' ≫ A.identityIdealPowerOrderMap h =
      A.identityIdealPowerOrderMap (h.trans h') := by
    apply (cancel_mono (A.one.ker ^ l).toModulesι).mp
    simp only [Category.assoc,identityIdealPowerOrderMap_comp_ι]
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  ext s
  apply LocalLinearHom.ext'
  intro V x
  change s.app V (Hom.app (A.identityIdealPowerOrderMap h) V.left
      (Hom.app (A.identityIdealPowerOrderMap h') V.left x)) =
    s.app V (Hom.app (A.identityIdealPowerOrderMap (h.trans h')) V.left x)
  exact congrArg (fun y => s.app V y)
    (ConcreteCategory.congr_hom (congrArg (fun k => Hom.app k V.left) he) x)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorOrderMap_trans
