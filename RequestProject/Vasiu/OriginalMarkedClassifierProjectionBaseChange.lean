import RequestProject.Vasiu.OriginalMarkedClassifierCartesianProjection
import RequestProject.Vasiu.OriginalMarkedFamilyBaseChange

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual coefficient-change naturality of the chosen classifier projection.
The comparison follows from native marked Cartesian uniqueness, not from an
assumed compatibility of chosen isomorphisms. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
open AbelianSchemeCore StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve WeierstrassCubic
variable (R0 : Type) [CommRing R0] {T U : Type} [CommRing T] [CommRing U]
  [Algebra R0 T] [Algebra R0 U]
variable (M : OriginalMarkedFamily T) (phi : T →ₐ[R0] U)

theorem classifierProjection_baseChange :
    classifierProjection R0 (M.baseChange phi.toRingHom) =
      pullback.fst M.family.hom (Spec.map (CommRingCat.ofHom phi.toRingHom)) ≫
        classifierProjection R0 M := by
  let k := Spec.map (CommRingCat.ofHom phi.toRingHom)
  let F := Spec.map (CommRingCat.ofHom (classifierAlgHom R0 M).toRingHom)
  let L := M.baseChange phi.toRingHom
  have hLF : Spec.map (CommRingCat.ofHom (classifierAlgHom R0 L).toRingHom) = k ≫ F := by
    change Spec.map (CommRingCat.ofHom (classifierAlgHom R0 (M.baseChange phi.toRingHom)).toRingHom) = _
    rw [classifierAlgHom_baseChange,nativeAlgHomSpec_comp]
  have hcomp : Spec.map (CommRingCat.ofHom (phi.comp (classifierAlgHom R0 M)).toRingHom) = k ≫ F :=
    nativeAlgHomSpec_comp R0 phi (classifierAlgHom R0 M)
  have hcart := classifierProjection_cartesian R0 L
  rw [hLF] at hcart
  have h0 := classifierProjection_origin R0 L
  have h1 := classifierProjection_first R0 L
  have h2 := classifierProjection_second R0 L
  rw [hLF] at h0 h1 h2
  have hg0 : L.family.one ≫ (pullback.fst M.family.hom k ≫ classifierProjection R0 M) =
      (k ≫ F) ≫ yOriginSection (universalCurve R0) := by
    change (M.family.baseChange k).one ≫ (pullback.fst M.family.hom k ≫ classifierProjection R0 M) = _
    rw [← Category.assoc,M.family.baseChange_one_comp_fst,Category.assoc,
      classifierProjection_origin,Category.assoc]
  have hg1 : L.first.val ≫ (pullback.fst M.family.hom k ≫ classifierProjection R0 M) =
      (k ≫ F) ≫ (universalMarkedPresentation R0).firstSection := by
    change (M.family.localMarkedLiftSection k M.first).val ≫ _ = _
    rw [M.family.localMarkedLiftSection_eq_sectionBaseChangeLift]
    exact markedCartesian_baseChange_section M.family.hom F (classifierProjection R0 M) k
      M.first.val M.first.property _ (classifierProjection_first R0 M)
  have hg2 : L.second.val ≫ (pullback.fst M.family.hom k ≫ classifierProjection R0 M) =
      (k ≫ F) ≫ (universalMarkedPresentation R0).secondSection := by
    change (M.family.localMarkedLiftSection k M.second).val ≫ _ = _
    rw [M.family.localMarkedLiftSection_eq_sectionBaseChangeLift]
    exact markedCartesian_baseChange_section M.family.hom F (classifierProjection R0 M) k
      M.second.val M.second.property _ (classifierProjection_second R0 M)
  exact markedCartesianComparison_unique (universalMarkedPresentation R0)
    (phi.comp (classifierAlgHom R0 M)).toRingHom L.family.hom
    (classifierProjection R0 L) (by rw [hcomp]; exact hcart)
    (pullback.fst M.family.hom k ≫ classifierProjection R0 M)
    (by
      rw [hcomp]
      exact markedCartesian_baseChange M.family.hom
        (structureMorphism (universalCurve R0)) F (classifierProjection R0 M) k
        (classifierProjection_cartesian R0 M))
    L.family.one L.first.val L.second.val L.family.one_hom L.first.property L.second.property
    (by rw [hcomp]; exact h0) (by rw [hcomp]; exact hg0)
    (by rw [hcomp]; exact h1) (by rw [hcomp]; exact hg1)
    (by rw [hcomp]; exact h2) (by rw [hcomp]; exact hg2)

theorem classifierProjectedSection_baseChange
    (P : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom) :
    (classifierProjectedSection R0 (M.baseChange phi.toRingHom)
      (M.family.localMarkedLiftSection (Spec.map (CommRingCat.ofHom phi.toRingHom)) P)).val =
      Spec.map (CommRingCat.ofHom phi.toRingHom) ≫ (classifierProjectedSection R0 M P).val := by
  rw [classifierProjectedSection_val,classifierProjectedSection_val]
  change (M.family.localMarkedLiftSection _ P).val ≫
      classifierProjection R0 (M.baseChange phi.toRingHom) =
    _ ≫ (P.val ≫ classifierProjection R0 M)
  rw [classifierProjection_baseChange,M.family.localMarkedLiftSection_eq_sectionBaseChangeLift,
    ← Category.assoc,sectionBaseChangeLift_fst,Category.assoc]

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.classifierProjection_baseChange
#print axioms VasiuICM.OriginalMarkedFamily.classifierProjectedSection_baseChange
