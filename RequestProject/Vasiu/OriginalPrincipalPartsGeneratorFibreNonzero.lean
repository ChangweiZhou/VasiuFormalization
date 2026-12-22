import RequestProject.Vasiu.OriginalPrincipalPartsMatchedPullbackIso
import RequestProject.Vasiu.PrincipalPartsFrameNonzero
import RequestProject.Vasiu.PrincipalPartsMVOffIdentityDifference

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
open scoped BigOperators
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {R : Type u} [CommRing R]
  (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]

/-- A source principal part whose identity-chart readback is the class of a
frame stays nonzero on every actual field fibre in the source neighborhood. -/
theorem principalPart_pullback_ne_zero_of_frame_readback
    (V : (Spec (.of R)).Opens) (U : A.carrier.affineOpens)
    (hUV : U.1 ≤ A.hom ⁻¹ᵁ V) (hpre : A.one ⁻¹ᵁ U.1 = V)
    (η : Γ(A.identityDivisorModule 1,U.1)) (hη : IsFrameOn η U.1)
    (z : Γ((Scheme.Modules.pushforward A.hom).obj (A.identityPrincipalPartsModule 1),V))
    (hz : (A.identityPrincipalPartsModule 1).presheaf.map (homOfLE hUV).op z =
      Hom.app (A.identityPrincipalPartsProjection 1) U.1 η)
    {K : Type u} [Field K] (g : Spec (.of K) ⟶ Spec (.of R))
    (hgv : g ⁻¹ᵁ V = ⊤)
    (E : (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom g)).obj
      (A.identityDivisorModule 1) ≅ (A.baseChange g).identityDivisorModule 1)
    (J : (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom g)).obj
      (A.identityPrincipalPartsModule 1) ≅ (A.baseChange g).identityPrincipalPartsModule 1)
    (hπ : (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom g)).map
      (A.identityPrincipalPartsProjection 1) ≫ J.hom =
        E.hom ≫ (A.baseChange g).identityPrincipalPartsProjection 1) :
    Hom.app J.hom
      ((CategoryTheory.Limits.pullback.fst A.hom g) ⁻¹ᵁ (A.hom ⁻¹ᵁ V))
      (pullbackLocalSection (CategoryTheory.Limits.pullback.fst A.hom g) z) ≠ 0 := by
  let f := CategoryTheory.Limits.pullback.fst A.hom g
  letI : IsAffineHom g := inferInstance
  letI : IsAffineHom f := by
    change IsAffineHom (CategoryTheory.Limits.pullback.fst A.hom g)
    exact MorphismProperty.pullback_fst A.hom g inferInstance
  let B := A.baseChange g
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
      Scheme.Hom.comp_preimage,hpre,hgv]
  let θ : Γ(B.identityDivisorModule 1,O.1) :=
    Hom.app E.hom O.1 (pullbackLocalSection f η)
  have hθ : IsFrameOn θ O.1 := (hη.pullbackLocalSection f).map_iso E
  have hne := B.identityPrincipalPartsProjection_field_frame_ne_zero O hpreO θ hθ
  have hread : Hom.app J.hom O.1
      (pullbackLocalSection f
        ((A.identityPrincipalPartsModule 1).presheaf.map (homOfLE hUV).op z)) =
      Hom.app (B.identityPrincipalPartsProjection 1) O.1 θ := by
    rw [hz,pullbackLocalSection_app]
    exact ConcreteCategory.congr_hom
      (congrArg (fun k => Hom.app k O.1) hπ) (pullbackLocalSection f η)
  intro hzero
  apply hne
  rw [← hread,← map_homOfLE_pullbackLocalSection f hUV z,
    moduleHom_app_restrict,hzero,map_zero]

/-- One PRODUCED source section works on every field map landing in the
produced source affine neighborhood. The same E preserves the unit and
projection squares. No target generator is independently selected. -/
theorem exists_orderOne_principalPart_generator_field_nonzero
    (s : Spec (.of R)) :
    ∃ V : (Spec (.of R)).affineOpens, s ∈ V.1 ∧
      ∃ z : Γ((Scheme.Modules.pushforward A.hom).obj
        (A.identityPrincipalPartsModule 1),V.1),
      ∀ (K : Type u) [Field K] (g : Spec (.of K) ⟶ Spec (.of R)),
        g ⁻¹ᵁ V.1 = ⊤ →
        ∃ (E : (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom g)).obj
            (A.identityDivisorModule 1) ≅ (A.baseChange g).identityDivisorModule 1)
          (J : (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom g)).obj
            (A.identityPrincipalPartsModule 1) ≅ (A.baseChange g).identityPrincipalPartsModule 1),
          (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom g)).map
            (A.unitToIdentityDivisor 1) ≫ E.hom =
            (pullbackUnitIso (CategoryTheory.Limits.pullback.fst A.hom g)).hom ≫
              (A.baseChange g).unitToIdentityDivisor 1 ∧
          (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom g)).map
            (A.identityPrincipalPartsProjection 1) ≫ J.hom =
            E.hom ≫ (A.baseChange g).identityPrincipalPartsProjection 1 ∧
          Hom.app J.hom
            ((CategoryTheory.Limits.pullback.fst A.hom g) ⁻¹ᵁ (A.hom ⁻¹ᵁ V.1))
            (pullbackLocalSection (CategoryTheory.Limits.pullback.fst A.hom g) z) ≠ 0 := by
  obtain ⟨V,U,hUV,hpre,hs,t,ht,hI,H⟩ :=
    A.exists_identity_principal_parts_pushforward_coefficients s
  letI := IdentityChart.coefficientAlgebra A.hom U V hUV
  obtain ⟨η,hη,E,hE⟩ := H 1
  let z := E.symm (fun _ : Fin 1 => (1 : Γ(Spec (.of R),V.1)))
  have hz : (A.identityPrincipalPartsModule 1).presheaf.map (homOfLE hUV).op z =
      Hom.app (A.identityPrincipalPartsProjection 1) U.1 η := by
    simpa only [z,Fin.sum_univ_one,Fin.val_zero,pow_zero,map_one,mul_one,one_smul]
      using hE (fun _ : Fin 1 => (1 : Γ(Spec (.of R),V.1)))
  refine ⟨V,hs,z,?_⟩
  intro K _ g hgv
  obtain ⟨E',J',hunit,hproj⟩ := A.exists_identityPrincipalParts_matched_pullback_iso g 1
  exact ⟨E',J',hunit,hproj,
    A.principalPart_pullback_ne_zero_of_frame_readback V.1 U hUV hpre η hη z hz
      g hgv E' J' hproj⟩

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.principalPart_pullback_ne_zero_of_frame_readback
#print axioms VasiuICM.AbelianSchemeCore.exists_orderOne_principalPart_generator_field_nonzero
