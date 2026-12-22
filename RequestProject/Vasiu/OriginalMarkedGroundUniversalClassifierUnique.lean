import RequestProject.Vasiu.OriginalGroundMarkedUniversalComparison
import RequestProject.Vasiu.OriginalMarkedGroundUniversalFamilyIso
import RequestProject.Vasiu.MarkedCartesianBaseMorphismUnique

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Intrinsic unique global classifier for the original marked abelian curve.
Uniqueness is among arbitrary actual pointed/marked family comparisons,
not only classifiers associated with a fixed choice of local equations. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
namespace VasiuICM.AbelianSchemeCore
open WeierstrassCubic StandardModularIntegralLevelThree

theorem existsUnique_originalMarked_groundUniversalClassifier
    (R0 : Type) [CommRing R0] {T : Type} [CommRing T] [Algebra R0 T]
    (A : AbelianSchemeCore (Spec (.of T))) [SmoothOfRelativeDimension 1 A.hom]
    (P Q : SchemeHomOver (𝟙 (Spec (.of T))) A.hom)
    (hb : A.toCommGroupSchemeOver.IsDrinfeldBasisOver 3 (𝟙 _) P Q)
    (h3 : IsUnit (3 : T)) :
    ∃! F : Spec (.of T) ⟶ Spec (.of (CoordinateRing R0)),
      F ≫ Spec.map (CommRingCat.ofHom (algebraMap R0 (CoordinateRing R0))) =
        Spec.map (CommRingCat.ofHom (algebraMap R0 T)) ∧
      ∃ e : A.carrier ≅ pullback (structureMorphism (universalCurve R0)) F,
        OriginalGroundMarkedUniversalComparison R0 A P Q F e := by
  obtain ⟨F,e,hF,he,h0,hP,hQ⟩ := exists_originalMarked_groundUniversalFamilyIso R0 A P Q hb h3
  have hcomp : OriginalGroundMarkedUniversalComparison R0 A P Q F e := ⟨he,h0,hP,hQ⟩
  refine ⟨F,⟨hF,e,hcomp⟩,?_⟩
  rintro G ⟨hG,d,hd⟩
  obtain ⟨he0,he1,he2⟩ := originalGroundMarkedUniversalComparison_sections R0 A P Q F e hcomp
  obtain ⟨hd0,hd1,hd2⟩ := originalGroundMarkedUniversalComparison_sections R0 A P Q G d hd
  exact markedCartesianBaseMorphism_unique R0 A.hom G F hG hF
    (d.hom ≫ pullback.fst _ G) (e.hom ≫ pullback.fst _ F)
    (originalGroundMarkedUniversalComparison_cartesian R0 A P Q G d hd)
    (originalGroundMarkedUniversalComparison_cartesian R0 A P Q F e hcomp)
    A.one P.1 Q.1 A.one_hom P.2 Q.2 hd0 he0 hd1 he1 hd2 he2

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.existsUnique_originalMarked_groundUniversalClassifier
