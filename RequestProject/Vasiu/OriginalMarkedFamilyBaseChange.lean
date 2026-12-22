import RequestProject.Vasiu.OriginalMarkedIsoclassClassifier
import RequestProject.Vasiu.OriginalMarkedGroundClassifierBaseChange

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual pullback of the original family and its full ordered basis. The
action is geometric; its classifier formula only proves invariance afterward. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
open AbelianSchemeCore StandardModularIntegralLevelThree
variable {T U : Type} [CommRing T] [CommRing U]

def baseChange (A : OriginalMarkedFamily T) (phi : T →+* U) : OriginalMarkedFamily U where
  family := A.family.baseChange (Spec.map (CommRingCat.ofHom phi))
  relativeDimension := by
    letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
      smoothOfRelativeDimension_isStableUnderBaseChange 1
    change SmoothOfRelativeDimension 1 (pullback.snd A.family.hom (Spec.map (CommRingCat.ofHom phi)))
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1) _ _ inferInstance
  first := A.family.localMarkedLiftSection (Spec.map (CommRingCat.ofHom phi)) A.first
  second := A.family.localMarkedLiftSection (Spec.map (CommRingCat.ofHom phi)) A.second
  basis := by
    let k := Spec.map (CommRingCat.ofHom phi)
    let Pk := GoodReductionJacobian.schemeHomOverComp k (Category.comp_id k) A.first
    let Qk := GoodReductionJacobian.schemeHomOverComp k (Category.comp_id k) A.second
    have hb : A.family.toCommGroupSchemeOver.IsDrinfeldBasisOver 3 k Pk Qk :=
      CommGroupSchemeOver.IsDrinfeldBasisOver.test_natural A.family.toCommGroupSchemeOver
        (𝟙 _) k k (Category.comp_id k) 3 A.first A.second A.basis
    exact CommGroupSchemeOver.IsDrinfeldBasisOver.actualBaseChange A.family.toCommGroupSchemeOver k 3 Pk Qk hb
  three_isUnit := by simpa only [map_ofNat] using! A.three_isUnit.map phi

variable (R0 : Type) [CommRing R0] [Algebra R0 T] [Algebra R0 U]

theorem nativeAlgHomSpec_comp {C : Type} [CommRing C] [Algebra R0 C]
    (phi : T →ₐ[R0] U) (f : C →ₐ[R0] T) :
    Spec.map (CommRingCat.ofHom (phi.comp f).toRingHom) =
      Spec.map (CommRingCat.ofHom phi.toRingHom) ≫
        Spec.map (CommRingCat.ofHom f.toRingHom) := by
  change Spec.map (CommRingCat.ofHom f.toRingHom ≫ CommRingCat.ofHom phi.toRingHom) = _
  exact Spec.map_comp _ _

theorem classifierAlgHom_baseChange (A : OriginalMarkedFamily T) (phi : T →ₐ[R0] U) :
    classifierAlgHom R0 (A.baseChange phi.toRingHom) = phi.comp (classifierAlgHom R0 A) := by
  apply algHom_eq_of_spec_eq
  rw [classifierAlgHom_spec]
  have hcomp : Spec.map (CommRingCat.ofHom (phi.comp (classifierAlgHom R0 A)).toRingHom) =
      Spec.map (CommRingCat.ofHom phi.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (classifierAlgHom R0 A).toRingHom) :=
    nativeAlgHomSpec_comp R0 phi (classifierAlgHom R0 A)
  rw [hcomp,classifierAlgHom_spec]
  change originalMarkedGroundClassifierBaseChange R0 A.family A.first A.second A.basis A.three_isUnit phi = _
  exact originalMarkedGroundClassifier_baseChange R0 A.family A.first A.second A.basis A.three_isUnit phi

theorem isIsomorphic_baseChange {A B : OriginalMarkedFamily T}
    (h : IsIsomorphic A B) (phi : T →ₐ[R0] U) :
    IsIsomorphic (A.baseChange phi.toRingHom) (B.baseChange phi.toRingHom) := by
  apply (classifierAlgHom_eq_iff R0 _ _).1
  rw [classifierAlgHom_baseChange,classifierAlgHom_baseChange,
    (classifierAlgHom_eq_iff R0 A B).2 h]

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.baseChange
#print axioms VasiuICM.OriginalMarkedFamily.classifierAlgHom_baseChange
#print axioms VasiuICM.OriginalMarkedFamily.isIsomorphic_baseChange
