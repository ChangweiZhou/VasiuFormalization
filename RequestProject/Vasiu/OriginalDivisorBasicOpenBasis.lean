-- Actual original basic-open section basis.
-- M116 provides localization; all scalar actions are explicit and compatible.
import RequestProject.Vasiu.OriginalDivisorBasicOpenLocalization
import RequestProject.Vasiu.ActualCechPushforwardTop
import RequestProject.Vasiu.FiniteProjectiveLocalBasis
import RequestProject.Vasiu.LocalizedBasisActualScalars

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules ActualCech
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- Actual local base coefficients act via the actual structure-map app. -/
def identityDivisorBasicOpenSectionModule (n : ℕ) (r : Γ(S,⊤)) :
    Module Γ(S,S.basicOpen r)
      (baseSections A.hom (A.identityDivisorModule n) (A.hom ⁻¹ᵁ S.basicOpen r)) :=
  Module.compHom Γ(A.identityDivisorModule n,A.hom ⁻¹ᵁ S.basicOpen r)
    (A.hom.app (S.basicOpen r)).hom

/-- Naturality identifies the restricted local coefficient action with the
EXISTING ActualCech appLE action; neither is silently replaced. -/
theorem identityDivisorBasicOpenSectionScalarTower (n : ℕ) (r : Γ(S,⊤)) :
    letI := A.identityDivisorBasicOpenSectionModule n r
    IsScalarTower Γ(S,⊤) Γ(S,S.basicOpen r)
      (baseSections A.hom (A.identityDivisorModule n) (A.hom ⁻¹ᵁ S.basicOpen r)) := by
  letI := A.identityDivisorBasicOpenSectionModule n r
  apply IsScalarTower.of_algebraMap_smul
  intro a x
  dsimp only [baseSections] at x ⊢
  change (A.hom.app (S.basicOpen r)).hom
      ((S.presheaf.map (homOfLE (S.basicOpen_le r)).op).hom a) • (x : Γ(A.identityDivisorModule n,A.hom ⁻¹ᵁ S.basicOpen r)) =
    (A.hom.appLE ⊤ (A.hom ⁻¹ᵁ S.basicOpen r) (by simp)).hom a • (x : Γ(A.identityDivisorModule n,A.hom ⁻¹ᵁ S.basicOpen r))
  congr 1
  have h := ConcreteCategory.congr_hom
    (A.hom.map_appLE (show A.hom ⁻¹ᵁ S.basicOpen r ≤ A.hom ⁻¹ᵁ S.basicOpen r from le_rfl)
      (homOfLE (S.basicOpen_le r)).op) a
  have he : A.hom.appLE (S.basicOpen r) (A.hom ⁻¹ᵁ S.basicOpen r) le_rfl =
      A.hom.app (S.basicOpen r) := A.hom.appLE_eq_app
  simpa only [he,CommRingCat.comp_apply] using! h

/-- Conditional only on native finite-projectivity and the checked native
rank at this point. The original module localization is PRODUCED by M116. -/
theorem exists_identityDivisor_basicOpen_basis_of_native_rank
    (n k : ℕ)
    [Module.Finite Γ(S,⊤) Γ((pushforward A.hom).obj (A.identityDivisorModule n),⊤)]
    [Module.Projective Γ(S,⊤) Γ((pushforward A.hom).obj (A.identityDivisorModule n),⊤)]
    (s : S)
    (hrank : Module.rankAtStalk
      Γ((pushforward A.hom).obj (A.identityDivisorModule n),⊤) (S.toSpecΓ.base s) = k) :
    ∃ r : Γ(S,⊤), s ∈ S.basicOpen r ∧
      Nonempty (Module.Basis (Fin k) Γ(S,S.basicOpen r)
        Γ((pushforward A.hom).obj (A.identityDivisorModule n),S.basicOpen r)) := by
  classical
  let R := Γ(S,⊤)
  let M := baseSections A.hom (A.identityDivisorModule n) ⊤
  let ES := pushforwardTopSectionsEquiv A.hom (A.identityDivisorModule n)
  letI : Module.Finite R M := Module.Finite.equiv ES.symm
  letI : Module.Projective R M := Module.Projective.of_equiv ES.symm
  let p := S.toSpecΓ.base s
  have hM : Module.rankAtStalk M p = k :=
    (congrFun (Module.rankAtStalk_eq_of_equiv ES) p).trans hrank
  obtain ⟨r,hr,⟨br⟩⟩ := exists_localized_fin_basis_of_rankAtStalk p k hM
  have hs : s ∈ S.basicOpen r := by
    rw [← S.toSpecΓ_preimage_basicOpen r]
    exact hr
  let N := baseSections A.hom (A.identityDivisorModule n) (A.hom ⁻¹ᵁ S.basicOpen r)
  letI : Module Γ(S,S.basicOpen r) N := A.identityDivisorBasicOpenSectionModule n r
  letI : IsScalarTower R Γ(S,S.basicOpen r) N :=
    A.identityDivisorBasicOpenSectionScalarTower n r
  let f : M →ₗ[R] N := restrict A.hom (A.identityDivisorModule n) le_top
  letI : IsLocalizedModule (.powers r) f :=
    A.identityDivisor_sections_basicOpen_isLocalizedModule n r
  let b : Module.Basis (Fin k) Γ(S,S.basicOpen r) N :=
    basisOverActualLocalization r Γ(S,S.basicOpen r) f br
  exact ⟨r,hs,⟨b⟩⟩

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_basicOpen_basis_of_native_rank
