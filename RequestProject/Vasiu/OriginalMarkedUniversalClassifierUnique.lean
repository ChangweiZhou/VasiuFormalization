import RequestProject.Vasiu.OriginalMarkedUniversalComparison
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

theorem existsUnique_originalMarked_universalClassifier
    {R : Type} [CommRing R]
    (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]
    (P Q : SchemeHomOver (𝟙 (Spec (.of R))) A.hom)
    (hb : A.toCommGroupSchemeOver.IsDrinfeldBasisOver 3 (𝟙 _) P Q)
    (h3 : IsUnit (3 : R)) :
    ∃! F : Spec (.of R) ⟶ Spec (.of (CoordinateRing R)),
      F ≫ Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) = 𝟙 _ ∧
      ∃ e : A.carrier ≅ pullback (structureMorphism (universalCurve R)) F,
        A.OriginalMarkedUniversalComparison P Q F e := by
  obtain ⟨F,e,hF,he,h0,hP,hQ⟩ := A.exists_originalMarked_universalFamilyIso P Q hb h3
  have hcomp : A.OriginalMarkedUniversalComparison P Q F e := ⟨he,h0,hP,hQ⟩
  refine ⟨F,⟨hF,e,hcomp⟩,?_⟩
  rintro G ⟨hG,d,hd⟩
  have hself : Spec.map (CommRingCat.ofHom (algebraMap R R)) = 𝟙 (Spec (.of R)) := by
    change Spec.map (𝟙 (CommRingCat.of R)) = _
    exact Spec.map_id _
  obtain ⟨he0,he1,he2⟩ := A.originalMarkedUniversalComparison_sections P Q F e hcomp
  obtain ⟨hd0,hd1,hd2⟩ := A.originalMarkedUniversalComparison_sections P Q G d hd
  exact markedCartesianBaseMorphism_unique R A.hom G F
    (hG.trans hself.symm) (hF.trans hself.symm)
    (d.hom ≫ pullback.fst _ G) (e.hom ≫ pullback.fst _ F)
    (A.originalMarkedUniversalComparison_cartesian P Q G d hd)
    (A.originalMarkedUniversalComparison_cartesian P Q F e hcomp)
    A.one P.1 Q.1 A.one_hom P.2 Q.2 hd0 he0 hd1 he1 hd2 he2

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.existsUnique_originalMarked_universalClassifier
