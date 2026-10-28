import RequestProject.Vasiu.OriginalOpenIdentityCartierEquation
import RequestProject.Vasiu.LocalizedPrincipalPartsGenerator
import RequestProject.Vasiu.OriginalPrincipalPartsOpenSections

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
open scoped BigOperators
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {R : Type u} [CommRing R]
  (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]

/-- SAME produced V and SAME actual family B carry the global order-one
frame-readback generator and global principal-parts bases for EVERY order.
Both are obtained from one source `H : forall n, coefficients n` package. -/
theorem exists_localized_generator_cartier_and_all_frames
    (s : Spec (.of R)) :
    ∃ V : (Spec (.of R)).affineOpens, s ∈ V.1 ∧
      let B := A.baseChange V.1.ι
      ∃ (O : B.carrier.affineOpens) (η : Γ(B.identityDivisorModule 1,O.1))
        (z : Γ(B.identityPrincipalPartsModule 1,⊤)),
        B.one ⁻¹ᵁ O.1 = ⊤ ∧ IsFrameOn η O.1 ∧
        (B.identityPrincipalPartsModule 1).presheaf.map (homOfLE le_top).op z =
          Hom.app (B.identityPrincipalPartsProjection 1) O.1 η ∧
        (∀ n : ℕ, (∃ θn : Γ(B.identityDivisorModule n,O.1), IsFrameOn θn O.1) ∧
          Nonempty (Module.Basis (Fin n) Γ(V.1,⊤)
            (ActualCech.baseSections B.hom (B.identityPrincipalPartsModule n) ⊤))) ∧
        ∃ τ : Γ(B.carrier,O.1), τ ∈ nonZeroDivisors Γ(B.carrier,O.1) ∧
          B.one.ker.ideal O = Ideal.span {τ} ∧
          ∀ n : ℕ, ∃ ξ : Γ((B.one.ker ^ n).toModules,O.1), IsFrameOn ξ O.1 ∧
            Hom.app (B.one.ker ^ n).toModulesι O.1 ξ = τ^n := by
  obtain ⟨V,U,hUV,hpre,hs,t,ht,hI,H⟩ :=
    A.exists_identity_principal_parts_pushforward_coefficients s
  letI := IdentityChart.coefficientAlgebra A.hom U V hUV
  have hbases (n : ℕ) : Nonempty (Module.Basis (Fin n) Γ(V.1,⊤)
      (ActualCech.baseSections (A.baseChange V.1.ι).hom
        ((A.baseChange V.1.ι).identityPrincipalPartsModule n) ⊤)) := by
    obtain ⟨ηn,hηn,En,hEn⟩ := H n
    let b : Module.Basis (Fin n) Γ(Spec (.of R),V.1)
        Γ((Scheme.Modules.pushforward A.hom).obj (A.identityPrincipalPartsModule n),V.1) :=
      (Pi.basisFun Γ(Spec (.of R),V.1) (Fin n)).map En.symm
    obtain ⟨En',Jn',hunitn,hprojn⟩ :=
      A.exists_identityPrincipalParts_matched_pullback_iso V.1.ι n
    exact ⟨A.identityPrincipalPartsOpenBasis n V.1 Jn' b⟩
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
  obtain ⟨τ,hτ,hIτ⟩ := A.exists_open_identity_cartierEquation_on_preimage
    U V hUV hpre t ht hI O rfl
  have hpower (n : ℕ) : ∃ ξ : Γ((B.one.ker ^ n).toModules,O.1), IsFrameOn ξ O.1 ∧
      Hom.app (B.one.ker ^ n).toModulesι O.1 ξ = τ^n :=
    B.identityIdealPower_frames_of_regularEquation O τ hτ hIτ n
  have hW : f ⁻¹ᵁ (A.hom ⁻¹ᵁ V.1) = ⊤ := by
    rw [← Scheme.Hom.comp_preimage,CategoryTheory.Limits.pullback.condition,
      Scheme.Hom.comp_preimage,V.1.ι_preimage_self,Scheme.Hom.preimage_top]
  let θ := Hom.app E'.hom O.1 (pullbackLocalSection f η)
  let zB := Hom.app J'.hom ⊤
    (pullbackLocalSectionTop f (A.identityPrincipalPartsModule 1) (A.hom ⁻¹ᵁ V.1) hW z)
  have hall (n : ℕ) : (∃ θn : Γ(B.identityDivisorModule n,O.1), IsFrameOn θn O.1) ∧
      Nonempty (Module.Basis (Fin n) Γ(V.1,⊤)
        (ActualCech.baseSections B.hom (B.identityPrincipalPartsModule n) ⊤)) := by
    obtain ⟨ηn,hηn,En,hEn⟩ := H n
    obtain ⟨En',Jn',hunitn,hprojn⟩ :=
      A.exists_identityPrincipalParts_matched_pullback_iso V.1.ι n
    exact ⟨⟨Hom.app En'.hom O.1 (pullbackLocalSection f ηn),
      (hηn.pullbackLocalSection f).map_iso En'⟩,hbases n⟩
  refine ⟨V,hs,O,θ,zB,hpreO,(hη.pullbackLocalSection f).map_iso E',?_,hall,
    τ,hτ,hIτ,hpower⟩
  change (B.identityPrincipalPartsModule 1).presheaf.map (homOfLE le_top).op
    (Hom.app J'.hom ⊤ _) = _
  rw [← moduleHom_app_restrict,pullbackLocalSectionTop_restrict f
    (A.identityPrincipalPartsModule 1) (A.hom ⁻¹ᵁ V.1) hW z hUV,hz,pullbackLocalSection_app]
  exact ConcreteCategory.congr_hom
    (congrArg (fun k => Hom.app k O.1) hproj) (pullbackLocalSection f η)

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_localized_generator_cartier_and_all_frames
