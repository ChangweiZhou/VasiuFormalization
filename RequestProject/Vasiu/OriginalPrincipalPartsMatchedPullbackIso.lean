import RequestProject.Vasiu.OriginalPrincipalPartsPullbackIso

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S T : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom] (g : T ⟶ S)

theorem exists_identityPrincipalParts_matched_pullback_iso (n : ℕ) :
    ∃ (E : (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom g)).obj
        (A.identityDivisorModule n) ≅ (A.baseChange g).identityDivisorModule n)
      (J : (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom g)).obj
        (A.identityPrincipalPartsModule n) ≅ (A.baseChange g).identityPrincipalPartsModule n),
      (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom g)).map
        (A.unitToIdentityDivisor n) ≫ E.hom =
        (pullbackUnitIso (CategoryTheory.Limits.pullback.fst A.hom g)).hom ≫
          (A.baseChange g).unitToIdentityDivisor n ∧
      (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom g)).map
        (A.identityPrincipalPartsProjection n) ≫ J.hom =
      E.hom ≫ (A.baseChange g).identityPrincipalPartsProjection n := by
  obtain ⟨E,hE⟩ := A.exists_identityDivisor_pullback_iso g n
  obtain ⟨J,hJ⟩ := exists_pullback_effective_cokernel_iso
    (CategoryTheory.Limits.pullback.fst A.hom g) (A.identityDivisorModule n)
    ((A.baseChange g).identityDivisorModule n) (A.unitToIdentityDivisor n)
    ((A.baseChange g).unitToIdentityDivisor n) E hE
  refine ⟨E,J,?_,hJ⟩
  have heff : pullbackEffectiveMap (CategoryTheory.Limits.pullback.fst A.hom g)
      (A.identityDivisorModule n) (A.unitToIdentityDivisor n) ≫ E.hom =
      (A.baseChange g).unitToIdentityDivisor n := by
    apply globalSectionHomEquiv.symm.injective
    exact hE
  calc
    _ = (pullbackUnitIso (CategoryTheory.Limits.pullback.fst A.hom g)).hom ≫
        (pullbackEffectiveMap (CategoryTheory.Limits.pullback.fst A.hom g)
          (A.identityDivisorModule n) (A.unitToIdentityDivisor n) ≫ E.hom) := by
      simp only [pullbackEffectiveMap,Category.assoc,Iso.hom_inv_id_assoc]
    _ = _ := by rw [heff]

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identityPrincipalParts_matched_pullback_iso
