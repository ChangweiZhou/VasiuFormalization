import RequestProject.Vasiu.OriginalMarkedGroundUniversalClassifierUnique

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The canonical original-family classifier, selected from its intrinsic
unique universal property rather than from any chosen local presentation. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
namespace VasiuICM.AbelianSchemeCore
open WeierstrassCubic StandardModularIntegralLevelThree
variable (R0 : Type) [CommRing R0] {T : Type} [CommRing T] [Algebra R0 T]
    (A : AbelianSchemeCore (Spec (.of T))) [SmoothOfRelativeDimension 1 A.hom]
    (P Q : SchemeHomOver (𝟙 (Spec (.of T))) A.hom)
    (hb : A.toCommGroupSchemeOver.IsDrinfeldBasisOver 3 (𝟙 _) P Q)
    (h3 : IsUnit (3 : T))

def originalMarkedGroundClassifier : Spec (.of T) ⟶ Spec (.of (CoordinateRing R0)) :=
  (existsUnique_originalMarked_groundUniversalClassifier R0 A P Q hb h3).choose

theorem originalMarkedGroundClassifier_spec :
    originalMarkedGroundClassifier R0 A P Q hb h3 ≫
      Spec.map (CommRingCat.ofHom (algebraMap R0 (CoordinateRing R0))) =
      Spec.map (CommRingCat.ofHom (algebraMap R0 T)) ∧
    ∃ e : A.carrier ≅ pullback (structureMorphism (universalCurve R0))
        (originalMarkedGroundClassifier R0 A P Q hb h3),
      OriginalGroundMarkedUniversalComparison R0 A P Q
        (originalMarkedGroundClassifier R0 A P Q hb h3) e :=
  (existsUnique_originalMarked_groundUniversalClassifier R0 A P Q hb h3).choose_spec.1

theorem originalMarkedGroundClassifier_eq_of_comparison
    (F : Spec (.of T) ⟶ Spec (.of (CoordinateRing R0)))
    (hF : F ≫ Spec.map (CommRingCat.ofHom (algebraMap R0 (CoordinateRing R0))) =
      Spec.map (CommRingCat.ofHom (algebraMap R0 T)))
    (e : A.carrier ≅ pullback (structureMorphism (universalCurve R0)) F)
    (he : OriginalGroundMarkedUniversalComparison R0 A P Q F e) :
    F = originalMarkedGroundClassifier R0 A P Q hb h3 :=
  (existsUnique_originalMarked_groundUniversalClassifier R0 A P Q hb h3).choose_spec.2 F ⟨hF,e,he⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.originalMarkedGroundClassifier
#print axioms VasiuICM.AbelianSchemeCore.originalMarkedGroundClassifier_spec
#print axioms VasiuICM.AbelianSchemeCore.originalMarkedGroundClassifier_eq_of_comparison
