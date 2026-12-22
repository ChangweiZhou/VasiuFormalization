import RequestProject.Vasiu.OriginalMarkedGroundClassifier
import RequestProject.Vasiu.OriginalGroundClassifierBaseChangeComparison

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Canonical fixed-ground classifier under arbitrary coefficient change.
The original full basis, three-unit, and smoothness are actually pulled back;
none is supplied anew for the changed family. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
namespace VasiuICM.AbelianSchemeCore
open WeierstrassCubic StandardModularIntegralLevelThree
variable (R0 : Type) [CommRing R0] {T U : Type} [CommRing T] [CommRing U]
    [Algebra R0 T] [Algebra R0 U]
    (A : AbelianSchemeCore (Spec (.of T))) [SmoothOfRelativeDimension 1 A.hom]
    (P Q : SchemeHomOver (𝟙 (Spec (.of T))) A.hom)
    (hb : A.toCommGroupSchemeOver.IsDrinfeldBasisOver 3 (𝟙 _) P Q)
    (h3 : IsUnit (3 : T)) (phi : T →ₐ[R0] U)

include hb in
private theorem originalMarked_basis_baseChange
    (k : Spec (.of U) ⟶ Spec (.of T)) :
    (A.baseChange k).toCommGroupSchemeOver.IsDrinfeldBasisOver 3 (𝟙 _)
      (A.localMarkedLiftSection k P) (A.localMarkedLiftSection k Q) := by
  let Pk := GoodReductionJacobian.schemeHomOverComp k (Category.comp_id k) P
  let Qk := GoodReductionJacobian.schemeHomOverComp k (Category.comp_id k) Q
  have htest : A.toCommGroupSchemeOver.IsDrinfeldBasisOver 3 k Pk Qk :=
    CommGroupSchemeOver.IsDrinfeldBasisOver.test_natural A.toCommGroupSchemeOver
      (𝟙 _) k k (Category.comp_id k) 3 P Q hb
  exact CommGroupSchemeOver.IsDrinfeldBasisOver.actualBaseChange
    A.toCommGroupSchemeOver k 3 Pk Qk htest

include h3 phi in
private theorem originalMarked_three_baseChange : IsUnit (3 : U) := by
  have hphi : phi.toRingHom (3 : T) = (3 : U) := map_natCast phi.toRingHom 3
  exact hphi ▸ h3.map phi.toRingHom

/-- The same canonical classifier construction applied to the actual changed
original family and its actual lifted ordered basis. -/
def originalMarkedGroundClassifierBaseChange : Spec (.of U) ⟶ Spec (.of (CoordinateRing R0)) := by
  let k := Spec.map (CommRingCat.ofHom phi.toRingHom)
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 (A.baseChange k).hom := by
    change SmoothOfRelativeDimension 1 (pullback.snd A.hom k)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1) A.hom k inferInstance
  exact originalMarkedGroundClassifier R0 (A.baseChange k)
    (A.localMarkedLiftSection k P) (A.localMarkedLiftSection k Q)
    (originalMarked_basis_baseChange A P Q hb k) (originalMarked_three_baseChange R0 h3 phi)

theorem originalMarkedGroundClassifier_baseChange :
    originalMarkedGroundClassifierBaseChange R0 A P Q hb h3 phi =
      Spec.map (CommRingCat.ofHom phi.toRingHom) ≫ originalMarkedGroundClassifier R0 A P Q hb h3 := by
  let k := Spec.map (CommRingCat.ofHom phi.toRingHom)
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 (A.baseChange k).hom := by
    change SmoothOfRelativeDimension 1 (pullback.snd A.hom k)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1) A.hom k inferInstance
  let hbU := originalMarked_basis_baseChange A P Q hb k
  let h3U := originalMarked_three_baseChange R0 h3 phi
  obtain ⟨hF,e,he⟩ := originalMarkedGroundClassifier_spec R0 A P Q hb h3
  obtain ⟨hG,d,hd⟩ := originalMarkedGroundClassifier_spec R0 (A.baseChange k)
    (A.localMarkedLiftSection k P) (A.localMarkedLiftSection k Q) hbU h3U
  exact originalGroundClassifier_baseChange_comparison R0 A P Q phi _ _ hF hG e he d hd

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.originalMarkedGroundClassifierBaseChange
#print axioms VasiuICM.AbelianSchemeCore.originalMarkedGroundClassifier_baseChange
