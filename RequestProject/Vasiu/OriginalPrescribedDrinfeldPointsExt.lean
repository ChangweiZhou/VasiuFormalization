import RequestProject.Vasiu.OriginalPrescribedDrinfeldOpenCut
import RequestProject.Vasiu.SpecOverNativeAlgebraMap
import RequestProject.Vasiu.ThreePowerSectionTransitionArithmetic

/-! Actual uniqueness of maps into the prescribed cut from its proved lower
section laws and universal lifting property. Affine points are determined by
their coefficient map and both literal markings. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
namespace OriginalPrescribedDrinfeldAlgebra
variable {R : Type} [CommRing R] {i : UnitDrinfeldLevel R} (D : OriginalPrescribedDrinfeldAlgebra R i)

theorem cutMap_cancel {Z : Scheme} (f g : Z ⟶ Spec (CommRingCat.of D.carrier))
    (he : f ≫ D.cutMap = g ≫ D.cutMap) : f=g := by
  have hp := congrArg (fun k => f ≫ k) D.cutMap_lower.1
  have hq := congrArg (fun k => f ≫ k) D.cutMap_lower.2
  have hcond := And.intro hp hq
  simp only [baseMap,Category.assoc] at hcond
  obtain ⟨l,hl,hu⟩ := (D.lifting_iff Z (f ≫ D.cutMap)).mp (by
    simpa only [Category.assoc] using! hcond)
  exact (hu f rfl).trans (hu g he.symm).symm

theorem points_ext {T : Type} [CommRing T] [Algebra (CoordinateRing R) T]
    (f g : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of D.carrier))
    (hf : f ≫ D.baseMap = Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T)))
    (hg : g ≫ D.baseMap = Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T)))
    (hP : f ≫ D.first.val = g ≫ D.first.val)
    (hQ : f ≫ D.second.val = g ≫ D.second.val) : f=g := by
  let C := universalDrinfeldPackage R i
  have hf' : (f ≫ D.cutMap) ≫ Spec.map (CommRingCat.ofHom
      (algebraMap (CoordinateRing R) C.B₀)) =
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T)) := by
    simpa only [baseMap,Category.assoc] using! hf
  have hg' : (g ≫ D.cutMap) ≫ Spec.map (CommRingCat.ofHom
      (algebraMap (CoordinateRing R) C.B₀)) =
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T)) := by
    simpa only [baseMap,Category.assoc] using! hg
  let ff := specOverNativeAlgHom (f ≫ D.cutMap) hf'
  let gg := specOverNativeAlgHom (g ≫ D.cutMap) hg'
  have heq : ff = gg := by
    apply C.algHom_ext
    apply (universalAbelianScheme R).toCommGroupSchemeOver.drinfeldPoint_ext
    · change Spec.map (CommRingCat.ofHom ff.toRingHom) ≫ C.univ.1.1.val =
        Spec.map (CommRingCat.ofHom gg.toRingHom) ≫ C.univ.1.1.val
      rw [specOverNativeAlgHom_spec,specOverNativeAlgHom_spec]
      exact (Category.assoc _ _ _).trans (hP.trans (Category.assoc _ _ _).symm)
    · change Spec.map (CommRingCat.ofHom ff.toRingHom) ≫ C.univ.1.2.val =
        Spec.map (CommRingCat.ofHom gg.toRingHom) ≫ C.univ.1.2.val
      rw [specOverNativeAlgHom_spec,specOverNativeAlgHom_spec]
      exact (Category.assoc _ _ _).trans (hQ.trans (Category.assoc _ _ _).symm)
  apply D.cutMap_cancel f g
  calc
    f ≫ D.cutMap = Spec.map (CommRingCat.ofHom ff.toRingHom) :=
      (specOverNativeAlgHom_spec _ _).symm
    _ = Spec.map (CommRingCat.ofHom gg.toRingHom) := by rw [heq]
    _ = g ≫ D.cutMap := specOverNativeAlgHom_spec _ _

end OriginalPrescribedDrinfeldAlgebra
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.OriginalPrescribedDrinfeldAlgebra.cutMap_cancel
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.OriginalPrescribedDrinfeldAlgebra.points_ext
