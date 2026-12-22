import RequestProject.Vasiu.OriginalGroundMarkedUniversalComparison
import RequestProject.Vasiu.MarkedCartesianBaseMorphismUnique
import RequestProject.Vasiu.MarkedCartesianBaseChangeTransport
import RequestProject.Vasiu.OriginalLocalMarkedPresentation
import RequestProject.Vasiu.OriginalNativeCoefficientRestrictionSections

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual marked family comparisons force fixed-ground classifier naturality
under arbitrary coefficient change. No flatness or classifier compatibility
is assumed. The comparison witnesses can be the original-only produced ones. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
namespace VasiuICM.AbelianSchemeCore
open WeierstrassCubic StandardModularIntegralLevelThree
variable (R0 : Type) [CommRing R0] {T U : Type} [CommRing T] [CommRing U]
  [Algebra R0 T] [Algebra R0 U]
  (A : AbelianSchemeCore (Spec (.of T)))
  (P Q : SchemeHomOver (𝟙 (Spec (.of T))) A.hom)
  (phi : T →ₐ[R0] U)

theorem originalGroundClassifier_baseChange_comparison
    (F : Spec (.of T) ⟶ Spec (.of (CoordinateRing R0)))
    (G : Spec (.of U) ⟶ Spec (.of (CoordinateRing R0)))
    (hF : F ≫ Spec.map (CommRingCat.ofHom (algebraMap R0 (CoordinateRing R0))) =
      Spec.map (CommRingCat.ofHom (algebraMap R0 T)))
    (hG : G ≫ Spec.map (CommRingCat.ofHom (algebraMap R0 (CoordinateRing R0))) =
      Spec.map (CommRingCat.ofHom (algebraMap R0 U)))
    (e : A.carrier ≅ pullback (structureMorphism (universalCurve R0)) F)
    (he : OriginalGroundMarkedUniversalComparison R0 A P Q F e)
    (d : (A.baseChange (Spec.map (CommRingCat.ofHom phi.toRingHom))).carrier ≅
      pullback (structureMorphism (universalCurve R0)) G)
    (hd : OriginalGroundMarkedUniversalComparison R0
      (A.baseChange (Spec.map (CommRingCat.ofHom phi.toRingHom)))
      (A.localMarkedLiftSection _ P) (A.localMarkedLiftSection _ Q) G d) :
    G = Spec.map (CommRingCat.ofHom phi.toRingHom) ≫ F := by
  let k := Spec.map (CommRingCat.ofHom phi.toRingHom)
  let B := A.baseChange k
  let f := e.hom ≫ pullback.fst (structureMorphism (universalCurve R0)) F
  let g := d.hom ≫ pullback.fst (structureMorphism (universalCurve R0)) G
  have hKF : (k ≫ F) ≫ Spec.map (CommRingCat.ofHom (algebraMap R0 (CoordinateRing R0))) =
      Spec.map (CommRingCat.ofHom (algebraMap R0 U)) := by
    rw [Category.assoc,hF]
    change Spec.map (CommRingCat.ofHom phi.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R0 T)) = _
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact phi.comp_algebraMap
  have Hf := originalGroundMarkedUniversalComparison_cartesian R0 A P Q F e he
  have Hg := originalGroundMarkedUniversalComparison_cartesian R0 B
    (A.localMarkedLiftSection k P) (A.localMarkedLiftSection k Q) G d hd
  obtain ⟨he0,he1,he2⟩ := originalGroundMarkedUniversalComparison_sections R0 A P Q F e he
  obtain ⟨hd0,hd1,hd2⟩ := originalGroundMarkedUniversalComparison_sections R0 B
    (A.localMarkedLiftSection k P) (A.localMarkedLiftSection k Q) G d hd
  have hzero : B.one ≫ (pullback.fst A.hom k ≫ f) =
      (k ≫ F) ≫ yOriginSection (universalCurve R0) := by
    rw [← Category.assoc,A.baseChange_one_comp_fst,Category.assoc,he0,Category.assoc]
  have hfirst : (A.localMarkedLiftSection k P).1 ≫ (pullback.fst A.hom k ≫ f) =
      (k ≫ F) ≫ (universalMarkedPresentation R0).firstSection := by
    rw [A.localMarkedLiftSection_eq_sectionBaseChangeLift]
    exact markedCartesian_baseChange_section A.hom F f k P.1 P.2 _ he1
  have hsecond : (A.localMarkedLiftSection k Q).1 ≫ (pullback.fst A.hom k ≫ f) =
      (k ≫ F) ≫ (universalMarkedPresentation R0).secondSection := by
    rw [A.localMarkedLiftSection_eq_sectionBaseChangeLift]
    exact markedCartesian_baseChange_section A.hom F f k Q.1 Q.2 _ he2
  exact markedCartesianBaseMorphism_unique R0 B.hom G (k ≫ F) hG hKF g
    (pullback.fst A.hom k ≫ f) Hg
    (markedCartesian_baseChange A.hom (structureMorphism (universalCurve R0)) F f k Hf)
    B.one (A.localMarkedLiftSection k P).1 (A.localMarkedLiftSection k Q).1
    B.one_hom (A.localMarkedLiftSection k P).2 (A.localMarkedLiftSection k Q).2
    hd0 hzero hd1 hfirst hd2 hsecond
end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.originalGroundClassifier_baseChange_comparison
