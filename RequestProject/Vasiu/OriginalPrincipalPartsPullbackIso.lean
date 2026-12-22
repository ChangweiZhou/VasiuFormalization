import RequestProject.Vasiu.OriginalIdentityDivisorPullbackIso
import RequestProject.Vasiu.IdentityDivisorExactSequence
import RequestProject.Vasiu.ModuleGlobalSectionHom
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules

/-- A matched effective-section pullback iso induces a literal sheaf cokernel
iso. Only right exactness of sheaf pullback is used. -/
theorem exists_pullback_effective_cokernel_iso
    {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules) (N : Y.Modules)
    (μ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M)
    (ν : (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) ⟶ N)
    (E : (Scheme.Modules.pullback f).obj M ≅ N)
    (h : Hom.app E.hom ⊤
      (Hom.app (pullbackEffectiveMap f M μ) ⊤ (1 : Γ(Y,⊤))) =
        Hom.app ν ⊤ (1 : Γ(Y,⊤))) :
    ∃ J : (Scheme.Modules.pullback f).obj (cokernel μ) ≅ cokernel ν,
      (Scheme.Modules.pullback f).map (cokernel.π μ) ≫ J.hom = E.hom ≫ cokernel.π ν := by
  have heff : pullbackEffectiveMap f M μ ≫ E.hom = ν := by
    apply globalSectionHomEquiv.symm.injective
    exact h
  have hsquare : (Scheme.Modules.pullback f).map μ ≫ E.hom = (pullbackUnitIso f).hom ≫ ν := by
    calc
      (Scheme.Modules.pullback f).map μ ≫ E.hom =
          (pullbackUnitIso f).hom ≫ (pullbackEffectiveMap f M μ ≫ E.hom) := by
        simp only [pullbackEffectiveMap,Category.assoc,Iso.hom_inv_id_assoc]
      _ = (pullbackUnitIso f).hom ≫ ν := by rw [heff]
  let E₀ := PreservesCokernel.iso (Scheme.Modules.pullback f) μ
  let E₁ := cokernel.mapIso ((Scheme.Modules.pullback f).map μ) ν (pullbackUnitIso f) E hsquare
  refine ⟨E₀ ≪≫ E₁,?_⟩
  change (Scheme.Modules.pullback f).map (cokernel.π μ) ≫ E₀.hom ≫ E₁.hom = _
  rw [← Category.assoc,PreservesCokernel.π_iso_hom]
  simp only [E₁,cokernel.mapIso_hom,cokernel.map,cokernel.π_desc]

namespace AbelianSchemeCore
variable {S T : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom] (g : T ⟶ S)

/-- Actual original principal-parts pullback, with its actual projection square.
This is NOT pushforward/global-section base change. -/
theorem exists_identityPrincipalParts_pullback_iso (n : ℕ) :
    ∃ (E : (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom g)).obj
        (A.identityDivisorModule n) ≅ (A.baseChange g).identityDivisorModule n)
      (J : (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom g)).obj
        (A.identityPrincipalPartsModule n) ≅ (A.baseChange g).identityPrincipalPartsModule n),
      (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom g)).map
        (A.identityPrincipalPartsProjection n) ≫ J.hom =
      E.hom ≫ (A.baseChange g).identityPrincipalPartsProjection n := by
  obtain ⟨E,hE⟩ := A.exists_identityDivisor_pullback_iso g n
  obtain ⟨J,hJ⟩ := exists_pullback_effective_cokernel_iso
    (CategoryTheory.Limits.pullback.fst A.hom g) (A.identityDivisorModule n)
    ((A.baseChange g).identityDivisorModule n) (A.unitToIdentityDivisor n)
    ((A.baseChange g).unitToIdentityDivisor n) E hE
  exact ⟨E,J,hJ⟩

end AbelianSchemeCore
end VasiuICM

#print axioms VasiuICM.exists_pullback_effective_cokernel_iso
#print axioms VasiuICM.AbelianSchemeCore.exists_identityPrincipalParts_pullback_iso
