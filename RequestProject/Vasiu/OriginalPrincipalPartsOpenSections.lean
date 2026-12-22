import RequestProject.Vasiu.OpenPushforwardRestriction
import RequestProject.Vasiu.OriginalPrincipalPartsMatchedPullbackIso
import RequestProject.Vasiu.ActualCechPushforwardTop
import RequestProject.Vasiu.IdentityPrincipalPartsPushforwardBasis

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM
open Scheme.Modules

/-- Exact local coefficient ring iso. Its first map is the actual inverse
open-immersion appIso; the second only identifies image(top) with V. -/
def openRestrictionCoefficientIso {S : Scheme.{u}} (V : S.Opens) :
    Γ(V,⊤) ≅ Γ(S,V) :=
  (V.ι.appIso ⊤).symm ≪≫ S.presheaf.mapIso (eqToIso V.ι_image_top.symm).op

def openRestrictionSectionModule {S : Scheme.{u}} (M : S.Modules) (V : S.Opens) :
    Module Γ(V,⊤) Γ(M,V) :=
  Module.compHom _ (openRestrictionCoefficientIso V).hom.hom
attribute [local instance] openRestrictionSectionModule

/-- Evaluation of native restriction, with its literal scalar transport. -/
def openRestrictionTopLinearEquiv {S : Scheme.{u}} (M : S.Modules) (V : S.Opens) :
    Γ(M.restrict V.ι,⊤) ≃ₗ[Γ(V,⊤)] Γ(M,V) := by
  let E := M.restrictAppIso V.ι ⊤ ≪≫
    M.presheaf.mapIso (eqToIso V.ι_image_top.symm).op
  refine
    { toFun := E.hom
      invFun := E.inv
      left_inv := Iso.hom_inv_id_apply E
      right_inv := Iso.inv_hom_id_apply E
      map_add' := fun a b => map_add _ a b
      map_smul' := ?_ }
  intro r s
  change M.presheaf.map (eqToHom V.ι_image_top.symm).op
      ((M.restrictAppIso V.ι ⊤).hom (r • s)) = _
  rw [smul_restrictAppIso_hom_apply,Scheme.Modules.map_smul]
  rfl

namespace AbelianSchemeCore
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- Original PP sections over V, with the actual D=Γ(V,top) action, identify
with genuine GLOBAL sections on the actual open-basechanged family. -/
def identityPrincipalPartsOpenSectionsEquiv (n : ℕ) (V : S.Opens)
    (J : (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom V.ι)).obj
      (A.identityPrincipalPartsModule n) ≅ (A.baseChange V.ι).identityPrincipalPartsModule n) :
    Γ((Scheme.Modules.pushforward A.hom).obj (A.identityPrincipalPartsModule n),V)
      ≃ₗ[Γ(V,⊤)] ActualCech.baseSections (A.baseChange V.ι).hom
        ((A.baseChange V.ι).identityPrincipalPartsModule n) ⊤ := by
  let B := A.baseChange V.ι
  let F := (Scheme.Modules.pushforward A.hom).obj (A.identityPrincipalPartsModule n)
  let E : F.restrict V.ι ≅ (Scheme.Modules.pushforward B.hom).obj
      (B.identityPrincipalPartsModule n) :=
    openPushforwardPullbackIso A.hom B.hom
      (CategoryTheory.Limits.pullback.fst A.hom V.ι) V.ι
      (IsPullback.of_hasPullback A.hom V.ι).flip (A.identityPrincipalPartsModule n) ≪≫
      (Scheme.Modules.pushforward B.hom).mapIso J
  let Etop : Γ(F.restrict V.ι,⊤) ≃ₗ[Γ(V,⊤)]
      Γ((Scheme.Modules.pushforward B.hom).obj (B.identityPrincipalPartsModule n),⊤) :=
    { toFun := Hom.app E.hom ⊤
      invFun := Hom.app E.inv ⊤
      left_inv := AnthropicModuleFramePullback.iso_inv_hom_app_apply E ⊤
      right_inv := AnthropicModuleFramePullback.iso_inv_hom_app_apply E.symm ⊤
      map_add' := fun x y => map_add _ x y
      map_smul' := fun r x => Hom.app_smul E.hom r x }
  exact (openRestrictionTopLinearEquiv F V).symm.trans
    (Etop.trans (ActualCech.pushforwardTopSectionsEquiv B.hom
      (B.identityPrincipalPartsModule n)).symm)

/-- Native Basis.mapCoeffs transfers coefficients through the actual open
ring iso before applying the section equivalence. No scalars are identified
by fiat and no localization/flatness of a field map is used. -/
def identityPrincipalPartsOpenBasis {κ : Type v} (n : ℕ) (V : S.Opens)
    (J : (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom V.ι)).obj
      (A.identityPrincipalPartsModule n) ≅ (A.baseChange V.ι).identityPrincipalPartsModule n)
    (b : Module.Basis κ Γ(S,V)
      Γ((Scheme.Modules.pushforward A.hom).obj (A.identityPrincipalPartsModule n),V)) :
    Module.Basis κ Γ(V,⊤) (ActualCech.baseSections (A.baseChange V.ι).hom
      ((A.baseChange V.ι).identityPrincipalPartsModule n) ⊤) := by
  let ρ := (openRestrictionCoefficientIso V).commRingCatIsoToRingEquiv
  let bD := b.mapCoeffs ρ.symm (by
    intro r x
    change ρ (ρ.symm r) • x = r • x
    rw [ρ.apply_symm_apply])
  exact bD.map (A.identityPrincipalPartsOpenSectionsEquiv n V J)

/-- One PRODUCED neighborhood has actual global PP bases for ALL orders on
its actual localized family. The source coefficient producer supplies V. -/
theorem exists_localized_identityPrincipalParts_global_bases
    {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
    [SmoothOfRelativeDimension 1 A.hom] (s : Spec (.of R)) :
    ∃ V : (Spec (.of R)).affineOpens, s ∈ V.1 ∧ ∀ n : ℕ,
      Nonempty (Module.Basis (Fin n) Γ(V.1,⊤)
        (ActualCech.baseSections (A.baseChange V.1.ι).hom
          ((A.baseChange V.1.ι).identityPrincipalPartsModule n) ⊤)) := by
  obtain ⟨V,hs,H⟩ := A.exists_identity_principal_parts_pushforward_basis s
  refine ⟨V,hs,?_⟩
  intro n
  obtain ⟨b⟩ := H n
  obtain ⟨E,J,hunit,hproj⟩ := A.exists_identityPrincipalParts_matched_pullback_iso V.1.ι n
  exact ⟨A.identityPrincipalPartsOpenBasis n V.1 J b⟩

end AbelianSchemeCore
end VasiuICM

#print axioms VasiuICM.openRestrictionTopLinearEquiv
#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalPartsOpenSectionsEquiv
#print axioms VasiuICM.AbelianSchemeCore.exists_localized_identityPrincipalParts_global_bases
