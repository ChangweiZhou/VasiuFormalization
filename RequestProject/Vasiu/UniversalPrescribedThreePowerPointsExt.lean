import RequestProject.Vasiu.UniversalPrescribedThreePowerAlgebraChoice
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
namespace PrescribedThreePowerAlgebra
variable {R : Type} [CommRing R] {r : ℕ} (D : PrescribedThreePowerAlgebra R r)

theorem cutMap_lower :
    (D.cutMap ≫ ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      _ (3^r) (threePowerBasisAlgebra R r).first).val = D.baseMap ≫ (universalIntrinsicFirst R).val) ∧
    (D.cutMap ≫ ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      _ (3^r) (threePowerBasisAlgebra R r).second).val = D.baseMap ≫ (universalIntrinsicSecond R).val) := by
  constructor
  · have h := D.first_lower
    rw [CommGroupSchemeOver.native_nsmul_val] at h ⊢
    change (D.cutMap ≫ (threePowerBasisAlgebra R r).first.val) ≫ _ = _ at h
    exact (Category.assoc _ _ _).symm.trans h
  · have h := D.second_lower
    rw [CommGroupSchemeOver.native_nsmul_val] at h ⊢
    change (D.cutMap ≫ (threePowerBasisAlgebra R r).second.val) ≫ _ = _ at h
    exact (Category.assoc _ _ _).symm.trans h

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
  let C := threePowerBasisAlgebra R r
  have hf' : (f ≫ D.cutMap) ≫ Spec.map (CommRingCat.ofHom
      (algebraMap (CoordinateRing R) C.carrier)) =
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T)) := by
    simpa only [baseMap,Category.assoc] using! hf
  have hg' : (g ≫ D.cutMap) ≫ Spec.map (CommRingCat.ofHom
      (algebraMap (CoordinateRing R) C.carrier)) =
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T)) := by
    simpa only [baseMap,Category.assoc] using! hg
  let ff := specOverNativeAlgHom (f ≫ D.cutMap) hf'
  let gg := specOverNativeAlgHom (g ≫ D.cutMap) hg'
  let P := schemeHomOverComp f hf D.first
  let Q := schemeHomOverComp f hf D.second
  have hb : (universalAbelianScheme R).toCommGroupSchemeOver.IsDrinfeldBasisOver
      (3^(r+1)) (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T))) P Q :=
    D.basis.test_natural (universalAbelianScheme R).toCommGroupSchemeOver
      D.baseMap _ f hf _ D.first D.second
  have hff : ff=C.classify P Q hb := by
    apply C.classify_unique P Q hb ff
    rw [specOverNativeAlgHom_spec]
    constructor <;> exact Category.assoc _ _ _
  have hgg : gg=C.classify P Q hb := by
    apply C.classify_unique P Q hb gg
    rw [specOverNativeAlgHom_spec]
    constructor
    · exact (Category.assoc _ _ _).trans hP.symm
    · exact (Category.assoc _ _ _).trans hQ.symm
  apply D.cutMap_cancel f g
  calc
    f ≫ D.cutMap = Spec.map (CommRingCat.ofHom ff.toRingHom) :=
      (specOverNativeAlgHom_spec _ _).symm
    _ = Spec.map (CommRingCat.ofHom gg.toRingHom) := by rw [hff,hgg]
    _ = g ≫ D.cutMap := specOverNativeAlgHom_spec _ _

end PrescribedThreePowerAlgebra
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.PrescribedThreePowerAlgebra.cutMap_cancel
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.PrescribedThreePowerAlgebra.points_ext
