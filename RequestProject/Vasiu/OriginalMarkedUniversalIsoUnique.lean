import RequestProject.Vasiu.OriginalMarkedUniversalComparison
import RequestProject.Vasiu.MarkedCartesianComparisonUnique

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Uniqueness of the actual marked carrier isomorphism over a fixed classifier.
No choice of local charts or coordinate changes appears in the statement. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
namespace VasiuICM.AbelianSchemeCore
open WeierstrassCubic StandardModularIntegralLevelThree

theorem originalMarkedUniversalComparison_iso_unique
    {R : Type} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
    (P Q : SchemeHomOver (𝟙 (Spec (.of R))) A.hom)
    (F : Spec (.of R) ⟶ Spec (.of (CoordinateRing R)))
    (e d : A.carrier ≅ pullback (structureMorphism (universalCurve R)) F)
    (he : A.OriginalMarkedUniversalComparison P Q F e)
    (hd : A.OriginalMarkedUniversalComparison P Q F d) : e = d := by
  obtain ⟨rho,rfl⟩ := Spec.map_surjective F
  obtain ⟨he0,he1,he2⟩ := A.originalMarkedUniversalComparison_sections P Q _ e he
  obtain ⟨hd0,hd1,hd2⟩ := A.originalMarkedUniversalComparison_sections P Q _ d hd
  have h := markedCartesianComparison_unique (universalMarkedPresentation R) rho.hom A.hom
    (e.hom ≫ pullback.fst _ _) (A.originalMarkedUniversalComparison_cartesian P Q _ e he)
    (d.hom ≫ pullback.fst _ _) (A.originalMarkedUniversalComparison_cartesian P Q _ d hd)
    A.one P.1 Q.1 A.one_hom P.2 Q.2 he0 hd0 he1 hd1 he2 hd2
  apply Iso.ext
  apply pullback.hom_ext
  · exact h
  · exact he.1.trans hd.1.symm

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.originalMarkedUniversalComparison_iso_unique
