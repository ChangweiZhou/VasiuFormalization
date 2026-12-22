import RequestProject.Vasiu.OriginalMarkedCarrierComparison
import RequestProject.Vasiu.OriginalMarkedGroundClassifier
import RequestProject.Vasiu.OriginalPointedGroupObjectIso

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The canonical classifier distinguishes exactly actual marked original
carrier isomorphism classes. No quotient or universe resizing is introduced. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
namespace VasiuICM.AbelianSchemeCore
variable (R0 : Type) [CommRing R0] {T : Type} [CommRing T] [Algebra R0 T]
    (A B : AbelianSchemeCore (Spec (CommRingCat.of T)))
    [SmoothOfRelativeDimension 1 A.hom] [SmoothOfRelativeDimension 1 B.hom]
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of T))) A.hom)
    (P' Q' : SchemeHomOver (𝟙 (Spec (CommRingCat.of T))) B.hom)
    (hb : A.toCommGroupSchemeOver.IsDrinfeldBasisOver 3 (𝟙 _) P Q)
    (hb' : B.toCommGroupSchemeOver.IsDrinfeldBasisOver 3 (𝟙 _) P' Q')
    (h3 : IsUnit (3:T))

theorem originalMarkedGroundClassifier_eq_of_markedIso
    (e : A.carrier ≅ B.carrier)
    (he : OriginalMarkedCarrierComparison A B P Q P' Q' e) :
    originalMarkedGroundClassifier R0 A P Q hb h3 =
      originalMarkedGroundClassifier R0 B P' Q' hb' h3 := by
  obtain ⟨hF,d,hd⟩ := originalMarkedGroundClassifier_spec R0 B P' Q' hb' h3
  exact (originalMarkedGroundClassifier_eq_of_comparison R0 A P Q hb h3 _ hF
    (e ≪≫ d) (originalGroundMarkedUniversalComparison_comp A B P Q P' Q' R0 _ e he d hd)).symm

theorem existsUnique_markedIso_of_originalMarkedGroundClassifier_eq
    (h : originalMarkedGroundClassifier R0 A P Q hb h3 =
      originalMarkedGroundClassifier R0 B P' Q' hb' h3) :
    ∃! e : A.carrier ≅ B.carrier, OriginalMarkedCarrierComparison A B P Q P' Q' e := by
  have hA := (originalMarkedGroundClassifier_spec R0 A P Q hb h3).2
  rw [h] at hA
  obtain ⟨a,ha⟩ := hA
  obtain ⟨_,b,hb⟩ := originalMarkedGroundClassifier_spec R0 B P' Q' hb' h3
  exact existsUnique_markedCarrierIso_of_universalComparisons A B P Q P' Q' R0 _ a b ha hb

/-- The recovered carrier isomorphism is genuinely compatible with the
independently specified group objects, with exactly the same marked maps. -/
theorem exists_markedGroupIso_of_originalMarkedGroundClassifier_eq
    (h : originalMarkedGroundClassifier R0 A P Q hb h3 =
      originalMarkedGroundClassifier R0 B P' Q' hb' h3) :
    ∃ E : Grp.mk A.toCommGroupSchemeOver.overObj ≅ Grp.mk B.toCommGroupSchemeOver.overObj,
      A.one ≫ E.hom.hom.hom.left = B.one ∧
      P.val ≫ E.hom.hom.hom.left = P'.val ∧
      Q.val ≫ E.hom.hom.hom.left = Q'.val ∧
      ∀ n, A.toCommGroupSchemeOver.mulByN n ≫ E.hom.hom.hom.left =
        E.hom.hom.hom.left ≫ B.toCommGroupSchemeOver.mulByN n := by
  obtain ⟨e,⟨he,h0,hP,hQ⟩,_⟩ :=
    existsUnique_markedIso_of_originalMarkedGroundClassifier_eq R0 A B P Q P' Q' hb hb' h3 h
  let E := A.pointedGroupObjectIso B.toCommGroupSchemeOver e he h0
  have hE : E.hom.hom.hom.left = e.hom :=
    A.pointedGroupObjectIso_hom_left B.toCommGroupSchemeOver e he h0
  refine ⟨E,?_,?_,?_,?_⟩
  · simpa only [hE] using! h0
  · simpa only [hE] using! hP
  · simpa only [hE] using! hQ
  · intro n
    rw [hE]
    exact A.pointedMorphism_mulByN B.toCommGroupSchemeOver e.hom he h0 n

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.originalMarkedGroundClassifier_eq_of_markedIso
#print axioms VasiuICM.AbelianSchemeCore.existsUnique_markedIso_of_originalMarkedGroundClassifier_eq
#print axioms VasiuICM.AbelianSchemeCore.exists_markedGroupIso_of_originalMarkedGroundClassifier_eq
