import RequestProject.External.FLT.IntegerMatrixLifting
import Mathlib.GroupTheory.QuotientGroup.Basic
import RequestProject.Vasiu.StandardModularIntegralResidueThree
import RequestProject.Vasiu.StandardModularPrincipalLevelEquality

/-!
# Reduction of integral finite-adelic GL2 modulo three

The lift uses the existing integral inverse-pair theorem. Injectivity of the
integral-product inclusion proves multiplicativity. The scalar residue kernel
then identifies the kernel on the existing represented integral subgroup with
the production principal level at three. Integer lifts prove surjectivity;
the resulting group isomorphism identifies the exact production quotient.
-/

namespace VasiuICM
noncomputable section
open GeneralLinearTwoFiniteAdeleCompactness
open GeneralLinearCoordinate

private def integralMatrixLift (g : generalLinearTwoMatrixIntegralSubgroup) :
    Matrix.GeneralLinearGroup (Fin 2) RationalFiniteAdeleIntegralProduct :=
  let z := (inversePairMatrixUnit_surjective g.val g.property).choose
  { val := z.val.1
    inv := z.val.2
    val_inv := z.property.1
    inv_val := z.property.2 }

private theorem integralMatrixLift_spec (g : generalLinearTwoMatrixIntegralSubgroup) :
    Matrix.GeneralLinearGroup.map integralRingHom (integralMatrixLift g) = g.val := by
  exact (inversePairMatrixUnit_surjective g.val g.property).choose_spec

private theorem integralMatrixMap_injective :
    Function.Injective (Matrix.GeneralLinearGroup.map (n := Fin 2) integralRingHom) := by
  intro a b h
  apply Units.ext
  apply Matrix.map_injective integralRingHom_injective
  exact congrArg Units.val h

private def integralMatrixLiftHom : generalLinearTwoMatrixIntegralSubgroup →*
    Matrix.GeneralLinearGroup (Fin 2) RationalFiniteAdeleIntegralProduct where
  toFun := integralMatrixLift
  map_one' := by
    apply integralMatrixMap_injective
    rw [integralMatrixLift_spec, map_one]
    rfl
  map_mul' g h := by
    apply integralMatrixMap_injective
    rw [integralMatrixLift_spec, map_mul, integralMatrixLift_spec, integralMatrixLift_spec]
    rfl

def integralMatrixModThree : generalLinearTwoMatrixIntegralSubgroup →*
    Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
  (Matrix.GeneralLinearGroup.map integralFiniteAdeleModThree).comp integralMatrixLiftHom

private theorem residue_entry_iff (x : RationalFiniteAdeleIntegralProduct) (i j : Fin 2) :
    integralFiniteAdeleModThree x = (if i = j then 1 else 0) ↔
      finiteAdeleIntegralMultiple 3 (integralRingHom x - if i = j then 1 else 0) := by
  have h := integralFiniteAdeleModThree_eq_zero_iff_multiple
    (x - if i = j then 1 else 0)
  change integralFiniteAdeleModThree (x - if i = j then 1 else 0) = 0 ↔
    finiteAdeleIntegralMultiple 3 (integralRingHom (x - if i = j then 1 else 0)) at h
  by_cases hij : i = j
  · simpa only [if_pos hij, map_sub, map_one, sub_eq_zero] using! h
  · simpa only [if_neg hij, map_sub, map_zero, sub_eq_zero] using! h

theorem integralMatrixModThree_eq_one_iff (g : generalLinearTwoMatrixIntegralSubgroup) :
    integralMatrixModThree g = 1 ↔ generalLinearTwoMatrixPrincipalCongruent 3 g.val := by
  have hentry (i j : Fin 2) :
      integralRingHom ((integralMatrixLift g).val i j) = g.val.val i j :=
    congrArg (fun a : GeneralLinearTwoFiniteAdeleMatrixGroup => a.val i j)
      (integralMatrixLift_spec g)
  constructor
  · intro h i j
    have hij := congrArg (fun a : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) => a.val i j) h
    change integralFiniteAdeleModThree ((integralMatrixLift g).val i j) =
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) i j at hij
    rw [Matrix.one_apply] at hij
    have hm := (residue_entry_iff _ i j).mp hij
    rw [hentry] at hm
    exact hm
  · intro h
    apply Units.ext
    apply Matrix.ext
    intro i j
    change integralFiniteAdeleModThree ((integralMatrixLift g).val i j) =
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) i j
    rw [Matrix.one_apply, residue_entry_iff, hentry]
    exact h i j

theorem integralMatrixModThree_ker :
    integralMatrixModThree.ker =
      (generalLinearTwoMatrixPrincipalLevel 3).comap
        generalLinearTwoMatrixIntegralSubgroup.subtype := by
  ext g
  change integralMatrixModThree g = 1 ↔
    generalLinearTwoMatrixIntegral g.val ∧ generalLinearTwoMatrixPrincipalCongruent 3 g.val
  rw [integralMatrixModThree_eq_one_iff]
  exact ⟨fun h => ⟨g.property,h⟩, And.right⟩

private def integralPointMatrixHom : generalLinearTwoFiniteAdeleIntegralLevel →*
    generalLinearTwoMatrixIntegralSubgroup where
  toFun g := ⟨affineGroupPointsMulEquiv (Fin 2) ℚ g.val, g.property⟩
  map_one' := Subtype.ext (map_one (affineGroupPointsMulEquiv (Fin 2) ℚ))
  map_mul' g h := Subtype.ext (map_mul (affineGroupPointsMulEquiv (Fin 2) ℚ) g.val h.val)

def integralPointModThree : generalLinearTwoFiniteAdeleIntegralLevel →*
    Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
  integralMatrixModThree.comp integralPointMatrixHom

theorem integralPointModThree_ker :
    integralPointModThree.ker =
      (generalLinearTwoFiniteAdelePrincipalLevel 3).comap
        generalLinearTwoFiniteAdeleIntegralLevel.subtype := by
  ext g
  change integralMatrixModThree (integralPointMatrixHom g) = 1 ↔
    generalLinearTwoMatrixIntegral (integralPointMatrixHom g).val ∧
      generalLinearTwoMatrixPrincipalCongruent 3 (integralPointMatrixHom g).val
  rw [integralMatrixModThree_eq_one_iff]
  exact ⟨fun h => ⟨(integralPointMatrixHom g).property,h⟩, And.right⟩

theorem integralPointModThree_ker_modular_level
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    integralPointModThree.ker =
      (standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp hp5)).subgroup.comap
          generalLinearTwoFiniteAdeleIntegralLevel.subtype := by
  rw [standardModularCoverPrimeToPFiniteAdelicLevel_subgroup_eq_principal]
  exact integralPointModThree_ker


theorem integralMatrixModThree_surjective : Function.Surjective integralMatrixModThree := by
  intro q
  obtain ⟨a, ha⟩ := IntegerMatrixLifting.generalLinear_mod_three_surjective q
  let z := Matrix.GeneralLinearGroup.map
    (Int.castRingHom RationalFiniteAdeleIntegralProduct) a
  let g : generalLinearTwoMatrixIntegralSubgroup :=
    ⟨Matrix.GeneralLinearGroup.map integralRingHom z, by
      constructor
      · intro i j
        exact ⟨z.val i j, rfl⟩
      · intro i j
        exact ⟨z.inv i j, rfl⟩⟩
  have hlift : integralMatrixLift g = z := by
    apply integralMatrixMap_injective
    rw [integralMatrixLift_spec]
  refine ⟨g, ?_⟩
  rw [← ha]
  apply Units.ext
  ext i j
  change integralFiniteAdeleModThree ((integralMatrixLift g).val i j) =
    (a.val i j : ZMod 3)
  rw [hlift]
  change integralFiniteAdeleModThree (a.val i j : RationalFiniteAdeleIntegralProduct) =
    (a.val i j : ZMod 3)
  exact map_intCast integralFiniteAdeleModThree _

theorem integralPointModThree_surjective : Function.Surjective integralPointModThree := by
  intro q
  obtain ⟨g, hg⟩ := integralMatrixModThree_surjective q
  let e := affineGroupPointsMulEquiv (Fin 2) ℚ (A := RationalFiniteAdeleRing)
  let h : generalLinearTwoFiniteAdeleIntegralLevel := ⟨e.symm g.val, by
    change e (e.symm g.val) ∈ generalLinearTwoMatrixIntegralSubgroup
    rw [e.apply_symm_apply]
    exact g.property⟩
  have hh : integralPointMatrixHom h = g := by
    apply Subtype.ext
    exact e.apply_symm_apply g.val
  refine ⟨h, ?_⟩
  change integralMatrixModThree (integralPointMatrixHom h) = q
  rw [hh]
  exact hg

instance integralPointLevelThree_normal (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ((standardModularCoverPrimeToPFiniteAdelicLevel p hp
      (ModularPrincipalLevelIndex.three p hp hp5)).subgroup.comap
        generalLinearTwoFiniteAdeleIntegralLevel.subtype).Normal := by
  rw [← integralPointModThree_ker_modular_level p hp hp5]
  infer_instance

def integralPointLevelThreeQuotientEquiv (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    (generalLinearTwoFiniteAdeleIntegralLevel ⧸
      ((standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp hp5)).subgroup.comap
          generalLinearTwoFiniteAdeleIntegralLevel.subtype)) ≃*
      Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
  (QuotientGroup.quotientMulEquivOfEq
    (integralPointModThree_ker_modular_level p hp hp5).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective integralPointModThree
        integralPointModThree_surjective)

theorem integralPointLevelThreeQuotientEquiv_mk (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (g : generalLinearTwoFiniteAdeleIntegralLevel) :
    integralPointLevelThreeQuotientEquiv p hp hp5 (QuotientGroup.mk g) =
      integralPointModThree g := rfl



theorem integralMatrixModThree_of_integer
    (z : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (g : generalLinearTwoMatrixIntegralSubgroup)
    (h : g.val = Matrix.GeneralLinearGroup.map (Int.castRingHom RationalFiniteAdeleRing) z) :
    integralMatrixModThree g =
      Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 3)) z := by
  have hlift : integralMatrixLift g =
      Matrix.GeneralLinearGroup.map (Int.castRingHom RationalFiniteAdeleIntegralProduct) z := by
    apply integralMatrixMap_injective
    rw [integralMatrixLift_spec, h]
    apply Units.ext
    apply Matrix.ext
    intro i j
    change (z.val i j : RationalFiniteAdeleRing) =
      integralRingHom (z.val i j : RationalFiniteAdeleIntegralProduct)
    exact (map_intCast integralRingHom _).symm
  apply Units.ext
  ext i j
  change integralFiniteAdeleModThree ((integralMatrixLift g).val i j) =
    (z.val i j : ZMod 3)
  rw [hlift]
  exact map_intCast integralFiniteAdeleModThree _

theorem integralMatrixModThree_integer_transition
    (z : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (k l : generalLinearTwoMatrixIntegralSubgroup)
    (h : k.val = Matrix.GeneralLinearGroup.map (Int.castRingHom RationalFiniteAdeleRing) z * l.val) :
    integralMatrixModThree k =
      Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 3)) z * integralMatrixModThree l := by
  have hi : (k * l⁻¹).val =
      Matrix.GeneralLinearGroup.map (Int.castRingHom RationalFiniteAdeleRing) z := by
    change k.val * l.val⁻¹ = _
    rw [h]
    group
  have he := integralMatrixModThree_of_integer z (k * l⁻¹) hi
  rw [map_mul, map_inv] at he
  calc
    integralMatrixModThree k =
        (integralMatrixModThree k * (integralMatrixModThree l)⁻¹) *
          integralMatrixModThree l := by group
    _ = _ := by rw [he]


end
end VasiuICM
