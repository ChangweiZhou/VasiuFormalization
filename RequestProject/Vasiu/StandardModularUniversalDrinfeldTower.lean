import RequestProject.Crystalline.IntrinsicDrinfeldLevelForget
import RequestProject.Vasiu.StandardModularUniversalDrinfeldLevelModuliPackage

/-! # The actual invertible-level Drinfeld tower of the universal curve

Each level represents genuine intrinsic basis pairs. Transition maps forget
level by scaling those original sections. The scheme tower and its inverse
limit reuse the existing representing-package and ring-colimit construction.
-/

noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open AlgebraicGeometry CategoryTheory Limits StandardModularIntegralLevelThree

variable (R : Type) [CommRing R]

/-- The actual invertible levels, ordered by divisibility. -/
structure UnitDrinfeldLevel where
  val : ℕ
  two_le : 2 ≤ val
  isUnit : IsUnit (val : CoordinateRing R)

instance : Preorder (UnitDrinfeldLevel R) where
  le i j := i.val ∣ j.val
  le_refl i := dvd_refl i.val
  le_trans _ _ _ := dvd_trans

def universalDrinfeldPackage (i : UnitDrinfeldLevel R) :
    LevelModuli.LevelModuliPackageAbs (CoordinateRing R)
      (universalDrinfeldLevelModuliDatum R i.val) :=
  Classical.choose (exists_finite_universalDrinfeldLevelModuliPackage R i.val i.two_le i.isUnit)

instance universalDrinfeldPackage_finite (i : UnitDrinfeldLevel R) :
    Module.Finite (CoordinateRing R) (universalDrinfeldPackage R i).B₀ :=
  Classical.choose_spec (exists_finite_universalDrinfeldLevelModuliPackage R i.val i.two_le i.isUnit)

local instance : SmoothOfRelativeDimension 1
    (universalAbelianScheme R).toCommGroupSchemeOver.hom :=
  projectiveCurveToBase_smoothOfRelativeDimension R

local instance (i : UnitDrinfeldLevel R) :
    Etale ((universalAbelianScheme R).toCommGroupSchemeOver.torsion i.val).hom :=
  universalAbelianScheme_torsion_etale R i.val i.isUnit

def universalDrinfeldForget {i j : UnitDrinfeldLevel R} (hij : i ≤ j) :
    LevelModuli.ModuliForget (universalDrinfeldLevelModuliDatum R j.val)
      (universalDrinfeldLevelModuliDatum R i.val) :=
  (universalAbelianScheme R).toCommGroupSchemeOver.drinfeldModuliForget
    (universalJInvariant R) i.two_le j.two_le hij

/-- The represented tower with actual section-scaling transition maps. -/
def universalDrinfeldTower : LevelModuli.PrincipalLevelTower (CoordinateRing R) where
  Index := UnitDrinfeldLevel R
  datum i := universalDrinfeldLevelModuliDatum R i.val
  package := universalDrinfeldPackage R
  forget := universalDrinfeldForget R
  forget_refl i T _ _ x := by
    exact (universalAbelianScheme R).toCommGroupSchemeOver.drinfeldPointLower_self i.two_le x
  forget_trans {i j k} hij hjk T _ _ x := by
    exact (universalAbelianScheme R).toCommGroupSchemeOver.drinfeldPointLower_comp
      i.two_le j.two_le k.two_le hij hjk x

instance universalDrinfeldTower_struct_finite (i : UnitDrinfeldLevel R) :
    IsFinite ((universalDrinfeldTower R).structMor i) := by
  change IsFinite (Spec.map (CommRingCat.ofHom
    (algebraMap (CoordinateRing R) (universalDrinfeldPackage R i).B₀)))
  apply (IsFinite.SpecMap_iff _).mpr
  exact RingHom.finite_algebraMap.mpr (universalDrinfeldPackage_finite R i)

/-- The actual transition schemes are finite over their lower represented level. -/
theorem universalDrinfeldTower_transition_finite {i j : UnitDrinfeldLevel R}
    (hij : i ≤ j) : IsFinite ((universalDrinfeldTower R).transition hij) := by
  haveI : IsFinite ((universalDrinfeldTower R).transition hij ≫
      (universalDrinfeldTower R).structMor i) := by
    rw [LevelModuli.PrincipalLevelTower.transition_structMor]
    infer_instance
  exact IsFinite.of_comp _ ((universalDrinfeldTower R).structMor i)

instance : IsDirected (UnitDrinfeldLevel R) (· ≤ ·) where
  directed i j := by
    let k : UnitDrinfeldLevel R :=
      ⟨i.val * j.val, le_trans i.two_le
          (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide : 0 < 2) j.two_le)),
        by simpa only [Nat.cast_mul] using! i.isUnit.mul j.isUnit⟩
    exact ⟨k, dvd_mul_right _ _, dvd_mul_left _ _⟩

instance [Nonempty (UnitDrinfeldLevel R)] : Nonempty (universalDrinfeldTower R).Index :=
  inferInstanceAs (Nonempty (UnitDrinfeldLevel R))

instance : IsDirected (universalDrinfeldTower R).Index (· ≤ ·) :=
  inferInstanceAs (IsDirected (UnitDrinfeldLevel R) (· ≤ ·))

/-- The actual inverse limit of the represented invertible-level schemes. -/
def universalDrinfeldLimit : Scheme := (universalDrinfeldTower R).limitModel

theorem universalDrinfeldLimit_existsUnique_lift {Z : Scheme}
    (g : ∀ i : UnitDrinfeldLevel R, Z ⟶ (universalDrinfeldTower R).obj i)
    (hg : ∀ {i j : UnitDrinfeldLevel R} (h : i ≤ j),
      g j ≫ (universalDrinfeldTower R).transition h = g i) :
    ∃! v : Z ⟶ universalDrinfeldLimit R,
      ∀ i, v ≫ (universalDrinfeldTower R).proj i = g i :=
  (universalDrinfeldTower R).existsUnique_lift g hg

/-- When an invertible level exists, all projections have the same arithmetic base map. -/
theorem universalDrinfeldLimit_proj_base [Nonempty (UnitDrinfeldLevel R)]
    (i : UnitDrinfeldLevel R) :
    (universalDrinfeldTower R).proj i ≫ (universalDrinfeldTower R).structMor i =
      (universalDrinfeldTower R).limitStruct :=
  (universalDrinfeldTower R).proj_structMor i

end VasiuICM.StandardModularUniversalProjectiveCurve
