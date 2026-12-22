import RequestProject.Vasiu.OriginalDirectNativeModelSpecNormalization
import RequestProject.Vasiu.OriginalNativeIntrinsicThreeMarking
import RequestProject.Vasiu.IntrinsicDrinfeldBasisTestNaturality
import RequestProject.Vasiu.IntrinsicDrinfeldBasisBaseChangeLift

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Exact marked native presentations from the original intrinsic basis on
an affine local model. The original sections are restricted and lifted by
literal graphs along the same direct coefficient map. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
namespace VasiuICM.AbelianSchemeCore
open WeierstrassCubic VasiuFLT.ModularCurve
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

def localMarkedLiftSection {B : Type u} [CommRing B]
    (k : Spec (.of B) ⟶ Spec (.of R))
    (P : SchemeHomOver (𝟙 (Spec (.of R))) A.hom) :
    SchemeHomOver (𝟙 (Spec (.of B))) (A.baseChange k).hom :=
  A.toCommGroupSchemeOver.baseChangeLiftSection k
    (schemeHomOverComp k (Category.comp_id k) P)

def HasNativeMarkedLocalModel
    (P Q : SchemeHomOver (𝟙 (Spec (.of R))) A.hom)
    {T : Scheme.{u}} [IsAffine T] (g : T ⟶ Spec (.of R)) : Prop :=
  let k := T.isoSpec.inv ≫ g
  ∃ (W : WeierstrassCurve Γ(T,⊤)) (hW : W.IsElliptic),
    letI := hW
    ∃ e : (A.baseChange k).carrier ≅ projectiveScheme W,
      e.hom ≫ structureMorphism W = (A.baseChange k).hom ∧
      (A.baseChange k).one ≫ e.hom = yOriginSection W ∧
      ∃ f h : AffineCoordinateRing W →ₐ[Γ(T,⊤)] Γ(T,⊤),
        (affineGroupSection W f).1 = (A.localMarkedLiftSection k P).1 ≫ e.hom ∧
        (affineGroupSection W h).1 = (A.localMarkedLiftSection k Q).1 ≫ e.hom ∧
        IsLevelPStructure W 3 (affineCoordinateMarking W f h)

theorem nativeMarkedLocalModel_of_pointedNativeModel
    [SmoothOfRelativeDimension 1 A.hom]
    (P Q : SchemeHomOver (𝟙 (Spec (.of R))) A.hom)
    (hb : A.toCommGroupSchemeOver.IsDrinfeldBasisOver 3 (𝟙 _) P Q)
    (h3 : IsUnit (3 : R))
    {T : Scheme.{u}} [IsAffine T] (g : T ⟶ Spec (.of R))
    (hm : HasPointedNativeWeierstrassModel (A.baseChange g)) :
    A.HasNativeMarkedLocalModel P Q g := by
  let k := T.isoSpec.inv ≫ g
  let B := A.baseChange k
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 B.hom := by
    change SmoothOfRelativeDimension 1 (pullback.snd A.hom k)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1) A.hom k inferInstance
  let Pk := schemeHomOverComp k (Category.comp_id k) P
  let Qk := schemeHomOverComp k (Category.comp_id k) Q
  have hbtest : A.toCommGroupSchemeOver.IsDrinfeldBasisOver 3 k Pk Qk :=
    CommGroupSchemeOver.IsDrinfeldBasisOver.test_natural
      A.toCommGroupSchemeOver (𝟙 _) k k (Category.comp_id k) 3 P Q hb
  have hblift : B.toCommGroupSchemeOver.IsDrinfeldBasisOver 3 (𝟙 _)
      (A.localMarkedLiftSection k P) (A.localMarkedLiftSection k Q) :=
    CommGroupSchemeOver.IsDrinfeldBasisOver.actualBaseChange
      A.toCommGroupSchemeOver k 3 Pk Qk hbtest
  let ρ : R →+* Γ(T,⊤) := ((Scheme.ΓSpecIso (.of R)).inv ≫ g.appTop).hom
  have h3T : IsUnit (3 : Γ(T,⊤)) := by
    have hρ : ρ (3 : R) = (3 : Γ(T,⊤)) := map_natCast ρ 3
    exact hρ ▸ h3.map ρ
  obtain ⟨W,hW,e,he,hp⟩ := A.exists_direct_pointedNativeModel_over_section_spectrum g hm
  letI := hW
  obtain ⟨f,h,hf,hh,hL⟩ :=
    B.exists_nativeAffineCoordinates_of_originalIntrinsicThreeBasis W e he hp h3T
      (A.localMarkedLiftSection k P) (A.localMarkedLiftSection k Q) hblift
  exact ⟨W,hW,e,he,hp,f,h,hf,hh,hL⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.nativeMarkedLocalModel_of_pointedNativeModel
