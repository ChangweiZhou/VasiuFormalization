import RequestProject.Vasiu.OriginalFieldCechBoundaryGeneration
import RequestProject.Vasiu.OriginalPrincipalPartsAffineLift

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual degree-zero and degree-one original
principal-parts rows. Injectivity and exactness are sectionwise; surjectivity
is the proved original affine lifting theorem. No cover/H1 conclusion assumed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules ActualCech
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
    [SmoothOfRelativeDimension 1 A.hom]

theorem identityPrincipalParts_sections_exact (n : ℕ) (V : A.carrier.Opens) :
    Function.Exact (sectionsHom A.hom (A.unitToIdentityDivisor n) V)
      (sectionsHom A.hom (A.identityPrincipalPartsProjection n) V) := by
  intro x
  constructor
  · intro hx
    exact A.identityPrincipalPartsProjection_section_kernel n V x hx
  · rintro ⟨a,rfl⟩
    exact ConcreteCategory.congr_hom
      (congrArg (fun f : (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) ⟶
        A.identityPrincipalPartsModule n => Hom.app f V)
        (A.identityDivisorShortComplex n).zero) a

theorem identityPrincipalParts_C0_row (n : ℕ)
    {ι : Type u} (U : ι → A.carrier.Opens) (hU : ∀ i, IsAffineOpen (U i)) :
    Function.Injective (mapZero A.hom U (A.unitToIdentityDivisor n)) ∧
    Function.Exact (mapZero A.hom U (A.unitToIdentityDivisor n))
      (mapZero A.hom U (A.identityPrincipalPartsProjection n)) ∧
    Function.Surjective (mapZero A.hom U (A.identityPrincipalPartsProjection n)) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro a b h
    funext i
    exact A.unitToIdentityDivisor_app_injective n (U i) (congrFun h i)
  · intro x
    constructor
    · intro hx
      have ha i : ∃ a : baseSections A.hom
          (SheafOfModules.unit A.carrier.ringCatSheaf) (U i),
          sectionsHom A.hom (A.unitToIdentityDivisor n) (U i) a = x i :=
        (A.identityPrincipalParts_sections_exact n (U i) (x i)).mp (congrFun hx i)
      choose a ha using ha
      exact ⟨a,funext ha⟩
    · rintro ⟨a,rfl⟩
      funext i
      exact (A.identityPrincipalParts_sections_exact n (U i) _).mpr ⟨a i,rfl⟩
  · intro x
    have ha i : ∃ a : baseSections A.hom (A.identityDivisorModule n) (U i),
        sectionsHom A.hom (A.identityPrincipalPartsProjection n) (U i) a = x i :=
      A.identityPrincipalPartsProjection_affine_surjective n (hU i) (x i)
    choose a ha using ha
    exact ⟨a,funext ha⟩

theorem identityPrincipalParts_C1_row (n : ℕ)
    {ι : Type u} (U : ι → A.carrier.Opens)
    (hU : ∀ i j, IsAffineOpen (U i ⊓ U j)) :
    Function.Injective (mapOne A.hom U (A.unitToIdentityDivisor n)) ∧
    Function.Exact (mapOne A.hom U (A.unitToIdentityDivisor n))
      (mapOne A.hom U (A.identityPrincipalPartsProjection n)) ∧
    Function.Surjective (mapOne A.hom U (A.identityPrincipalPartsProjection n)) :=
  A.identityPrincipalParts_C0_row n (fun ij : ι × ι => U ij.1 ⊓ U ij.2)
    (fun ij => hU ij.1 ij.2)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalParts_C0_row
#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalParts_C1_row
