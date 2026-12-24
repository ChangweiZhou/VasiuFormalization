import RequestProject.Vasiu.IdentityIdealPowerModuleInclusion
import RequestProject.Vasiu.ModuleLocalHomFromMorphism
import RequestProject.Vasiu.ModuleGlobalSectionHom
import RequestProject.Vasiu.IdentityDivisorExactSequence

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace AlgebraicGeometry.Scheme.Modules
variable {X : Scheme.{u}} {M N P : X.Modules}

/-- Precompose the actual local natural transformation on every subopen. -/
def LocalLinearHom.precompose {U : X.Opens} (φ : M ⟶ N)
    (f : LocalLinearHom N P U) : LocalLinearHom M P U :=
  ⟨Functor.whiskerLeft (Over.forget U).op φ.mapPresheaf ≫ f.val, by
    intro V r s
    change f.app V (Hom.app φ V.left (r • s)) =
      r • (f.app V (Hom.app φ V.left s))
    rw [Hom.app_smul,(f.app V).map_smul]⟩

@[simp] theorem LocalLinearHom.precompose_app {U : X.Opens} (φ : M ⟶ N)
    (f : LocalLinearHom N P U) (V : Over U) (s : Γ(M,V.left)) :
    (LocalLinearHom.precompose φ f).app V s = f.app V (Hom.app φ V.left s) := rfl

/-- Actual sheaf morphism of custom internal Hom objects. -/
def localHomPrecompose (φ : M ⟶ N) : localHom N P ⟶ localHom M P := by
  letI (U : X.Opensᵒᵖ) :
      Module (X.ringCatSheaf.obj.obj U) ((localLinearHomAbPresheaf N P).obj U) :=
    inferInstanceAs (Module Γ(X,U.unop) (LocalLinearHom N P U.unop))
  letI (U : X.Opensᵒᵖ) :
      Module (X.ringCatSheaf.obj.obj U) ((localLinearHomAbPresheaf M P).obj U) :=
    inferInstanceAs (Module Γ(X,U.unop) (LocalLinearHom M P U.unop))
  exact {
    val :=
      { app U := ModuleCat.ofHom
          { toFun := LocalLinearHom.precompose φ
            map_add' := by
              intro f g
              apply LocalLinearHom.ext'
              intro V s
              rfl
            map_smul' := by
              intro r f
              apply LocalLinearHom.ext'
              intro V s
              rfl }
        naturality {U V} i := by
          ext f
          apply LocalLinearHom.ext'
          intro W s
          rfl } }

@[simp] theorem localHomPrecompose_app (φ : M ⟶ N) (U : X.Opens)
    (f : Γ(localHom N P,U)) :
    Hom.app (localHomPrecompose (P := P) φ) U f = LocalLinearHom.precompose φ f := rfl

/-- Precomposition preserves the actual unit maps attached to actual
morphisms. Equality is checked on all subopens of the global Hom section. -/
theorem unitToLocalHom_comp_precompose (φ : M ⟶ N) (ν : N ⟶ P) :
    unitToLocalHom ν ≫ localHomPrecompose φ = unitToLocalHom (φ ≫ ν) := by
  apply globalSectionHomEquiv.symm.injective
  change Hom.app (localHomPrecompose φ) ⊤
      (Hom.app (unitToLocalHom ν) ⊤ (1 : Γ(X,⊤))) =
    Hom.app (unitToLocalHom (φ ≫ ν)) ⊤ (1 : Γ(X,⊤))
  rw [unitToLocalHom_app_one,unitToLocalHom_app_one,localHomPrecompose_app]
  apply LocalLinearHom.ext'
  intro V s
  rfl

end AlgebraicGeometry.Scheme.Modules

namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

/-- Genuine original positive pole-order map, obtained by dualizing the
actual identity-ideal power inclusion. No section quotient or cohomology
comparison is supplied as a hypothesis. -/
def identityDivisorPoleOrderMap (n : ℕ) :
    A.identityDivisorModule 1 ⟶ A.identityDivisorModule (n+1) :=
  localHomPrecompose (A.identityIdealPowerToOne n)

@[reassoc (attr := simp)]
theorem unitToIdentityDivisor_comp_poleOrderMap (n : ℕ) :
    A.unitToIdentityDivisor 1 ≫ A.identityDivisorPoleOrderMap n =
      A.unitToIdentityDivisor (n+1) := by
  change unitToLocalHom (A.one.ker ^ 1).toModulesι ≫
    localHomPrecompose (A.identityIdealPowerToOne n) =
      unitToLocalHom (A.one.ker ^ (n+1)).toModulesι
  rw [unitToLocalHom_comp_precompose,A.identityIdealPowerToOne_comp_ι]

/-- Actual original principal-parts pole-order map, induced by the genuine
commuting unit/divisor square. No injectivity/surjectivity is presumed. -/
def identityPrincipalPartsPoleOrderMap (n : ℕ) :
    A.identityPrincipalPartsModule 1 ⟶ A.identityPrincipalPartsModule (n+1) :=
  CategoryTheory.Limits.cokernel.map (A.unitToIdentityDivisor 1)
    (A.unitToIdentityDivisor (n+1)) (𝟙 _) (A.identityDivisorPoleOrderMap n)
    (by simpa using! A.unitToIdentityDivisor_comp_poleOrderMap n)

@[reassoc (attr := simp)]
theorem identityPrincipalPartsProjection_comp_poleOrderMap (n : ℕ) :
    A.identityPrincipalPartsProjection 1 ≫ A.identityPrincipalPartsPoleOrderMap n =
      A.identityDivisorPoleOrderMap n ≫ A.identityPrincipalPartsProjection (n+1) := by
  simp only [identityPrincipalPartsPoleOrderMap,identityPrincipalPartsProjection,
    CategoryTheory.Limits.cokernel.map,CategoryTheory.Limits.cokernel.π_desc]

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identityDivisorPoleOrderMap
#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalPartsPoleOrderMap
