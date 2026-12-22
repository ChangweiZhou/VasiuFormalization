import RequestProject.Vasiu.NativeTwoGeneratorTranslationInvariant
import Mathlib.Data.ZMod.Basic

/-! Unit reindexing of an ACTUAL torsion generator preserves its translation
invariants. This retains the original group, not merely its point cardinal. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM

theorem torsion_unit_power_inverse {G : Type*} [Group G] (n : ℕ) [NeZero n]
    (a : G) (ha : a^n=1) (u : (ZMod n)ˣ) :
    (a^u.val.val)^((u⁻¹).val.val) = a := by
  have hm : (u.val.val * (u⁻¹).val.val) % n = 1 % n := by
    have h := congrArg ZMod.val (Units.mul_inv u)
    simpa only [ZMod.val_mul,ZMod.val_one_eq_one_mod] using! h
  rw [← pow_mul,pow_eq_pow_mod _ ha,hm,← pow_eq_pow_mod 1 ha,pow_one]

namespace CommGroupSchemeOver
variable {S : Scheme} (G : CommGroupSchemeOver S)
variable {Z : Scheme} (f : G.carrier ⟶ Z)

theorem native_translation_unit_power_invariant_iff
    (n : ℕ) [NeZero n] (a : 𝟙_ (Over S) ⟶ G.overObj)
    (ha : a^n=1) (u : (ZMod n)ˣ) :
    (GrpObj.mulRight (a^u.val.val)).hom.left ≫ f = f ↔
      (GrpObj.mulRight a).hom.left ≫ f = f := by
  constructor
  · intro hu
    have h := G.native_translation_pow_invariant f (a^u.val.val) hu ((u⁻¹).val.val)
    rw [torsion_unit_power_inverse n a ha u] at h
    exact h
  · intro h
    exact G.native_translation_pow_invariant f a h u.val.val
end CommGroupSchemeOver
end VasiuICM
#print axioms VasiuICM.torsion_unit_power_inverse
#print axioms VasiuICM.CommGroupSchemeOver.native_translation_unit_power_invariant_iff
