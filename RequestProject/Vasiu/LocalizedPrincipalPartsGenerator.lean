import RequestProject.Vasiu.OriginalPrincipalPartsMatchedPullbackIso
import RequestProject.Vasiu.PrincipalPartsFrameNonzero
import RequestProject.Vasiu.PrincipalPartsMVOffIdentityDifference

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
open scoped BigOperators
namespace VasiuICM
open Scheme.Modules

/-- Literal top-open transport of an actual pulled local section. -/
def pullbackLocalSectionTop {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules)
    (W : X.Opens) (hW : f ⁻¹ᵁ W = ⊤) (z : Γ(M,W)) :
    Γ((Scheme.Modules.pullback f).obj M,⊤) :=
  ((Scheme.Modules.pullback f).obj M).presheaf.map (eqToHom hW.symm).op
    (pullbackLocalSection f z)

theorem pullbackLocalSectionTop_restrict {X Y : Scheme.{u}} (f : Y ⟶ X)
    (M : X.Modules) (W : X.Opens) (hW : f ⁻¹ᵁ W = ⊤) (z : Γ(M,W))
    {U : X.Opens} (hU : U ≤ W) :
    ((Scheme.Modules.pullback f).obj M).presheaf.map
      (homOfLE (show f ⁻¹ᵁ U ≤ ⊤ from le_top)).op
      (pullbackLocalSectionTop f M W hW z) =
      pullbackLocalSection f (M.presheaf.map (homOfLE hU).op z) := by
  dsimp only [pullbackLocalSectionTop]
  rw [show eqToHom hW.symm = homOfLE hW.symm.le from Subsingleton.elim _ _]
  rw [moduleRestriction_comp]
  exact map_homOfLE_pullbackLocalSection f hU z

namespace AbelianSchemeCore

/-- Global frame-readback criterion on ANY affine source, including the actual
localized base V.toScheme. No spectral replacement or iterated BC needed. -/
theorem global_principalPart_pullback_ne_zero_of_frame_readback
    {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)
    [SmoothOfRelativeDimension 1 A.hom]
    (U : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ U.1 = ⊤)
    (η : Γ(A.identityDivisorModule 1,U.1)) (hη : IsFrameOn η U.1)
    (z : Γ(A.identityPrincipalPartsModule 1,⊤))
    (hz : (A.identityPrincipalPartsModule 1).presheaf.map (homOfLE le_top).op z =
      Hom.app (A.identityPrincipalPartsProjection 1) U.1 η)
    {K : Type u} [Field K] (g : Spec (.of K) ⟶ S)
    (E : (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom g)).obj
      (A.identityDivisorModule 1) ≅ (A.baseChange g).identityDivisorModule 1)
    (J : (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom g)).obj
      (A.identityPrincipalPartsModule 1) ≅ (A.baseChange g).identityPrincipalPartsModule 1)
    (hπ : (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom g)).map
      (A.identityPrincipalPartsProjection 1) ≫ J.hom =
        E.hom ≫ (A.baseChange g).identityPrincipalPartsProjection 1) :
    Hom.app J.hom ⊤
      (pullbackLocalSection (CategoryTheory.Limits.pullback.fst A.hom g) z) ≠ 0 := by
  let f := CategoryTheory.Limits.pullback.fst A.hom g
  let B := A.baseChange g
  letI : IsAffineHom g := inferInstance
  letI : IsAffineHom f := by
    change IsAffineHom (CategoryTheory.Limits.pullback.fst A.hom g)
    exact MorphismProperty.pullback_fst A.hom g inferInstance
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 B.hom := by
    change SmoothOfRelativeDimension 1 (CategoryTheory.Limits.pullback.snd A.hom g)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1)
      A.hom g inferInstance
  let O : B.carrier.affineOpens := ⟨f ⁻¹ᵁ U.1,U.2.preimage f⟩
  have hpreO : B.one ⁻¹ᵁ O.1 = ⊤ := by
    change B.one ⁻¹ᵁ (f ⁻¹ᵁ U.1) = ⊤
    rw [← Scheme.Hom.comp_preimage,A.baseChange_one_comp_fst,
      Scheme.Hom.comp_preimage,hpre,Scheme.Hom.preimage_top]
  let θ : Γ(B.identityDivisorModule 1,O.1) :=
    Hom.app E.hom O.1 (pullbackLocalSection f η)
  have hθ : IsFrameOn θ O.1 := (hη.pullbackLocalSection f).map_iso E
  have hne := B.identityPrincipalPartsProjection_field_frame_ne_zero O hpreO θ hθ
  have hread : Hom.app J.hom O.1
      (pullbackLocalSection f
        ((A.identityPrincipalPartsModule 1).presheaf.map (homOfLE le_top).op z)) =
      Hom.app (B.identityPrincipalPartsProjection 1) O.1 θ := by
    rw [hz,pullbackLocalSection_app]
    exact ConcreteCategory.congr_hom
      (congrArg (fun k => Hom.app k O.1) hπ) (pullbackLocalSection f η)
  intro hzero
  apply hne
  rw [← hread,← map_homOfLE_pullbackLocalSection f le_top z,
    moduleHom_app_restrict]
  change (B.identityPrincipalPartsModule 1).presheaf.map
    (homOfLE (show O.1 ≤ ⊤ from le_top)).op
    (Hom.app J.hom ⊤ (pullbackLocalSection f z)) = 0
  rw [hzero,map_zero]

variable {R : Type u} [CommRing R]
  (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]

/-- The local family and its GLOBAL principal-part generator/frame are
produced from the original coefficient chart. No Γ(S,top)=Γ(S,V) assertion. -/
theorem exists_localized_orderOne_principalPart_frame_readback
    (s : Spec (.of R)) :
    ∃ V : (Spec (.of R)).affineOpens, s ∈ V.1 ∧
      let B := A.baseChange V.1.ι
      ∃ (O : B.carrier.affineOpens) (η : Γ(B.identityDivisorModule 1,O.1))
        (z : Γ(B.identityPrincipalPartsModule 1,⊤)),
        B.one ⁻¹ᵁ O.1 = ⊤ ∧ IsFrameOn η O.1 ∧
        (B.identityPrincipalPartsModule 1).presheaf.map (homOfLE le_top).op z =
          Hom.app (B.identityPrincipalPartsProjection 1) O.1 η := by
  obtain ⟨V,U,hUV,hpre,hs,t,ht,hI,H⟩ :=
    A.exists_identity_principal_parts_pushforward_coefficients s
  letI := IdentityChart.coefficientAlgebra A.hom U V hUV
  obtain ⟨η,hη,E,hE⟩ := H 1
  let z := E.symm (fun _ : Fin 1 => (1 : Γ(Spec (.of R),V.1)))
  have hz : (A.identityPrincipalPartsModule 1).presheaf.map (homOfLE hUV).op z =
      Hom.app (A.identityPrincipalPartsProjection 1) U.1 η := by
    simpa only [z,Fin.sum_univ_one,Fin.val_zero,pow_zero,map_one,mul_one,one_smul]
      using hE (fun _ : Fin 1 => (1 : Γ(Spec (.of R),V.1)))
  let B := A.baseChange V.1.ι
  let f := CategoryTheory.Limits.pullback.fst A.hom V.1.ι
  letI : IsAffine V.1.toScheme := V.2
  letI : IsAffineHom V.1.ι := inferInstance
  letI : IsAffineHom f := by
    change IsAffineHom (CategoryTheory.Limits.pullback.fst A.hom V.1.ι)
    exact MorphismProperty.pullback_fst A.hom V.1.ι inferInstance
  obtain ⟨E',J',hunit,hproj⟩ := A.exists_identityPrincipalParts_matched_pullback_iso V.1.ι 1
  let O : B.carrier.affineOpens := ⟨f ⁻¹ᵁ U.1,U.2.preimage f⟩
  have hpreO : B.one ⁻¹ᵁ O.1 = ⊤ := by
    change B.one ⁻¹ᵁ (f ⁻¹ᵁ U.1) = ⊤
    rw [← Scheme.Hom.comp_preimage,A.baseChange_one_comp_fst,
      Scheme.Hom.comp_preimage,hpre,V.1.ι_preimage_self]
  have hW : f ⁻¹ᵁ (A.hom ⁻¹ᵁ V.1) = ⊤ := by
    rw [← Scheme.Hom.comp_preimage,CategoryTheory.Limits.pullback.condition,
      Scheme.Hom.comp_preimage,V.1.ι_preimage_self,Scheme.Hom.preimage_top]
  let θ := Hom.app E'.hom O.1 (pullbackLocalSection f η)
  let zB := Hom.app J'.hom ⊤
    (pullbackLocalSectionTop f (A.identityPrincipalPartsModule 1) (A.hom ⁻¹ᵁ V.1) hW z)
  refine ⟨V,hs,O,θ,zB,hpreO,(hη.pullbackLocalSection f).map_iso E',?_⟩
  change (B.identityPrincipalPartsModule 1).presheaf.map (homOfLE le_top).op
    (Hom.app J'.hom ⊤ _) = _
  rw [← moduleHom_app_restrict,pullbackLocalSectionTop_restrict f
    (A.identityPrincipalPartsModule 1) (A.hom ⁻¹ᵁ V.1) hW z hUV,hz,pullbackLocalSection_app]
  exact ConcreteCategory.congr_hom
    (congrArg (fun k => Hom.app k O.1) hproj) (pullbackLocalSection f η)

/-- Produced actual localized family, GLOBAL generator/frame, and nonzero
literal pullback of that SAME generator for every field over its local base. -/
theorem exists_localized_orderOne_principalPart_generator_field_nonzero
    (s : Spec (.of R)) :
    ∃ V : (Spec (.of R)).affineOpens, s ∈ V.1 ∧
      let B := A.baseChange V.1.ι
      ∃ (O : B.carrier.affineOpens) (η : Γ(B.identityDivisorModule 1,O.1))
        (z : Γ(B.identityPrincipalPartsModule 1,⊤)),
        B.one ⁻¹ᵁ O.1 = ⊤ ∧ IsFrameOn η O.1 ∧
        (B.identityPrincipalPartsModule 1).presheaf.map (homOfLE le_top).op z =
          Hom.app (B.identityPrincipalPartsProjection 1) O.1 η ∧
        ∀ (K : Type u) [Field K] (g : Spec (.of K) ⟶ V.1.toScheme),
          ∃ (E : (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst B.hom g)).obj
              (B.identityDivisorModule 1) ≅ (B.baseChange g).identityDivisorModule 1)
            (J : (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst B.hom g)).obj
              (B.identityPrincipalPartsModule 1) ≅ (B.baseChange g).identityPrincipalPartsModule 1),
            (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst B.hom g)).map
              (B.unitToIdentityDivisor 1) ≫ E.hom =
              (pullbackUnitIso (CategoryTheory.Limits.pullback.fst B.hom g)).hom ≫
                (B.baseChange g).unitToIdentityDivisor 1 ∧
            (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst B.hom g)).map
              (B.identityPrincipalPartsProjection 1) ≫ J.hom =
              E.hom ≫ (B.baseChange g).identityPrincipalPartsProjection 1 ∧
            Hom.app J.hom ⊤
              (pullbackLocalSection (CategoryTheory.Limits.pullback.fst B.hom g) z) ≠ 0 := by
  obtain ⟨V,hs,O,η,z,hpre,hη,hz⟩ :=
    A.exists_localized_orderOne_principalPart_frame_readback s
  let B := A.baseChange V.1.ι
  letI : IsAffine V.1.toScheme := V.2
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 B.hom := by
    change SmoothOfRelativeDimension 1 (CategoryTheory.Limits.pullback.snd A.hom V.1.ι)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1)
      A.hom V.1.ι inferInstance
  refine ⟨V,hs,O,η,z,hpre,hη,hz,?_⟩
  intro K _ g
  obtain ⟨E,J,hunit,hproj⟩ := B.exists_identityPrincipalParts_matched_pullback_iso g 1
  exact ⟨E,J,hunit,hproj,
    B.global_principalPart_pullback_ne_zero_of_frame_readback O hpre η hη z hz g E J hproj⟩

end AbelianSchemeCore
end VasiuICM

#print axioms VasiuICM.AbelianSchemeCore.global_principalPart_pullback_ne_zero_of_frame_readback
#print axioms VasiuICM.AbelianSchemeCore.exists_localized_orderOne_principalPart_frame_readback
#print axioms VasiuICM.AbelianSchemeCore.exists_localized_orderOne_principalPart_generator_field_nonzero
