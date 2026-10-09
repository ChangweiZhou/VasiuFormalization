import RequestProject.Crystalline.IntrinsicDrinfeldEtaleModuliPackage
import RequestProject.Vasiu.StandardModularUniversalDrinfeldTower

/-! # Finite étaleness of the original represented invertible-level tower

The previously chosen representing packages are retained. Uniqueness of their
actual point functor transfers the constructed finite étale basis algebra to
each of those packages, and then to every genuine level-forgetting morphism.
-/

noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open AlgebraicGeometry CategoryTheory Limits StandardModularIntegralLevelThree

variable (R : Type) [CommRing R]

instance universalDrinfeldPackage_etale (i : UnitDrinfeldLevel R) :
    Algebra.Etale (CoordinateRing R) (universalDrinfeldPackage R i).B₀ := by
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  haveI : SmoothOfRelativeDimension 1 G.hom :=
    projectiveCurveToBase_smoothOfRelativeDimension R
  haveI : IsFinite (G.torsion i.val).hom :=
    universalAbelianScheme_torsion_isFinite R i.val i.isUnit
  haveI : Etale (G.torsion i.val).hom :=
    universalAbelianScheme_torsion_etale R i.val i.isUnit
  exact G.drinfeldLevelModuliPackage_etale i.val i.two_le (universalJInvariant R)
    (universalDrinfeldPackage R i)

instance universalDrinfeldTower_struct_etale (i : UnitDrinfeldLevel R) :
    Etale ((universalDrinfeldTower R).structMor i) := by
  change Etale (Spec.map (CommRingCat.ofHom
    (algebraMap (CoordinateRing R) (universalDrinfeldPackage R i).B₀)))
  exact (HasRingHomProperty.Spec_iff (P := @Etale)
    (φ := CommRingCat.ofHom
      (algebraMap (CoordinateRing R) (universalDrinfeldPackage R i).B₀))).mpr
    (RingHom.etale_algebraMap.mpr inferInstance)

instance universalDrinfeldTower_struct_flat (i : UnitDrinfeldLevel R) :
    Flat ((universalDrinfeldTower R).structMor i) := inferInstance

/-- The original section-scaling transition is finite étale. -/
theorem universalDrinfeldTower_transition_etale {i j : UnitDrinfeldLevel R}
    (hij : i ≤ j) : Etale ((universalDrinfeldTower R).transition hij) := by
  haveI : Etale ((universalDrinfeldTower R).transition hij ≫
      (universalDrinfeldTower R).structMor i) := by
    rw [LevelModuli.PrincipalLevelTower.transition_structMor]
    infer_instance
  exact Etale.of_comp _ ((universalDrinfeldTower R).structMor i)

theorem universalDrinfeldTower_transition_flat {i j : UnitDrinfeldLevel R}
    (hij : i ≤ j) : Flat ((universalDrinfeldTower R).transition hij) := by
  haveI := universalDrinfeldTower_transition_etale R hij
  infer_instance

end VasiuICM.StandardModularUniversalProjectiveCurve
