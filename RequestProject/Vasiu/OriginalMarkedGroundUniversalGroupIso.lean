import RequestProject.Vasiu.OriginalMarkedGroundUniversalFamilyIso
import RequestProject.Vasiu.OriginalPointedGroupObjectIso
import RequestProject.Vasiu.SeparatedOfOverBaseCarrierIso
import RequestProject.Vasiu.WeierstrassCubicCommGroupScheme

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The produced universal-family comparison respects the independently
constructed native group law. Neither group compatibility nor a local model
is assumed. The two original marked sections and every multiplication map
are retained on the actual base-changed universal group. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
namespace VasiuICM.AbelianSchemeCore
open WeierstrassCubic StandardModularIntegralLevelThree

local instance universalCurve_isElliptic (R : Type) [CommRing R] :
    (universalCurve R).IsElliptic :=
  (universalMarkedPresentation R).curve_isElliptic

theorem exists_originalMarked_groundUniversalGroupIso
    (R : Type) [CommRing R] {T : Type} [CommRing T] [Algebra R T]
    (A : AbelianSchemeCore (Spec (.of T))) [SmoothOfRelativeDimension 1 A.hom]
    (P Q : SchemeHomOver (𝟙 (Spec (.of T))) A.hom)
    (hb : A.toCommGroupSchemeOver.IsDrinfeldBasisOver 3 (𝟙 _) P Q)
    (h3 : IsUnit (3 : T)) :
    ∃ F : Spec (.of T) ⟶ Spec (.of (CoordinateRing R)),
    ∃ E : Grp.mk A.toCommGroupSchemeOver.overObj ≅
      Grp.mk ((projectiveCommGroupScheme (universalCurve R)).baseChange F).overObj,
      F ≫ Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) = Spec.map (CommRingCat.ofHom (algebraMap R T)) ∧
      A.one ≫ E.hom.hom.hom.left =
        ((projectiveCommGroupScheme (universalCurve R)).baseChange F).one ∧
      P.1 ≫ E.hom.hom.hom.left =
        sectionBaseChangeLift (structureMorphism (universalCurve R))
          (universalMarkedPresentation R).firstSection
          (affineAlgSection_over (universalCurve R) _) F ∧
      Q.1 ≫ E.hom.hom.hom.left =
        sectionBaseChangeLift (structureMorphism (universalCurve R))
          (universalMarkedPresentation R).secondSection
          (affineAlgSection_over (universalCurve R) _) F ∧
      ∀ n : ℕ, A.toCommGroupSchemeOver.mulByN n ≫ E.hom.hom.hom.left =
        E.hom.hom.hom.left ≫
          ((projectiveCommGroupScheme (universalCurve R)).baseChange F).mulByN n := by
  obtain ⟨F,e,hF,he,h0,hP,hQ⟩ := exists_originalMarked_groundUniversalFamilyIso R A P Q hb h3
  let G := projectiveCommGroupScheme (universalCurve R)
  let H := G.baseChange F
  have heH : e.hom ≫ H.hom = A.hom := he
  have hpoint : A.one ≫ e.hom = H.one := by
    rw [h0]
    apply pullback.hom_ext
    · exact (sectionBaseChangeLift_fst _ _ _ _).trans (G.baseChange_one_comp_fst F).symm
    · exact (sectionBaseChangeLift_snd _ _ _ _).trans (G.baseChange F).one_hom.symm
  letI : IsSeparated H.hom := isSeparated_of_overBase_carrierIso A.hom H.hom e heH
  let E := A.pointedGroupObjectIso H e heH hpoint
  have hE : E.hom.hom.hom.left = e.hom :=
    A.pointedGroupObjectIso_hom_left H e heH hpoint
  refine ⟨F,E,hF,?_,?_,?_,?_⟩
  · rw [hE]
    exact hpoint
  · rw [hE]
    exact hP
  · rw [hE]
    exact hQ
  · intro n
    rw [hE]
    exact A.pointedMorphism_mulByN H e.hom heH hpoint n

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_originalMarked_groundUniversalGroupIso
