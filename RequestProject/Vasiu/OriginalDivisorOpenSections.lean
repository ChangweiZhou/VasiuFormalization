import RequestProject.Vasiu.OriginalPrincipalPartsOpenSections
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.FinitePresentation

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! UNCOMPILED CANDIDATE. Actual original divisor open sections, with exact
open coefficient-ring transport. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]
section Transported
attribute [local instance] openRestrictionSectionModule

def identityDivisorOpenSectionsEquiv (n : ℕ) (V : S.Opens)
    (J : (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom V.ι)).obj
      (A.identityDivisorModule n) ≅ (A.baseChange V.ι).identityDivisorModule n) :
    Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule n),V)
      ≃ₗ[Γ(V,⊤)] Γ((Scheme.Modules.pushforward (A.baseChange V.ι).hom).obj
        ((A.baseChange V.ι).identityDivisorModule n),⊤) := by
  let B := A.baseChange V.ι
  let F := (Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule n)
  let E : F.restrict V.ι ≅ (Scheme.Modules.pushforward B.hom).obj
      (B.identityDivisorModule n) :=
    openPushforwardPullbackIso A.hom B.hom
      (CategoryTheory.Limits.pullback.fst A.hom V.ι) V.ι
      (IsPullback.of_hasPullback A.hom V.ι).flip (A.identityDivisorModule n) ≪≫
      (Scheme.Modules.pushforward B.hom).mapIso J
  let Etop : Γ(F.restrict V.ι,⊤) ≃ₗ[Γ(V,⊤)]
      Γ((Scheme.Modules.pushforward B.hom).obj (B.identityDivisorModule n),⊤) :=
    { toFun := Hom.app E.hom ⊤
      invFun := Hom.app E.inv ⊤
      left_inv := AnthropicModuleFramePullback.iso_inv_hom_app_apply E ⊤
      right_inv := AnthropicModuleFramePullback.iso_inv_hom_app_apply E.symm ⊤
      map_add' := fun x y => map_add _ x y
      map_smul' := fun r x => Hom.app_smul E.hom r x }
  exact (openRestrictionTopLinearEquiv F V).symm.trans
    Etop

end Transported
attribute [local instance] RingHomInvPair.of_ringEquiv

/-- Semilinear direction returns to the ORIGINAL Γ(S,V)-module structure. -/
def identityDivisorOpenSectionsSemilinearEquiv (n : ℕ) (V : S.Opens)
    (J : (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom V.ι)).obj
      (A.identityDivisorModule n) ≅ (A.baseChange V.ι).identityDivisorModule n) :
    Γ((pushforward (A.baseChange V.ι).hom).obj
      ((A.baseChange V.ι).identityDivisorModule n),⊤)
      ≃ₛₗ[RingHomClass.toRingHom (openRestrictionCoefficientIso V).commRingCatIsoToRingEquiv]
    Γ((pushforward A.hom).obj (A.identityDivisorModule n),V) := by
  letI := openRestrictionSectionModule ((pushforward A.hom).obj (A.identityDivisorModule n)) V
  let e := (A.identityDivisorOpenSectionsEquiv n V J).symm
  exact
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' := fun r x => e.map_smul r x }

/-- Finite/projective transfer uses the exact semilinear equivalence, not a
silent identification of Γ(V,top) and Γ(S,V). -/
theorem identityDivisorOpenSections_finite_projective (n : ℕ) (V : S.Opens)
    (J : (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom V.ι)).obj
      (A.identityDivisorModule n) ≅ (A.baseChange V.ι).identityDivisorModule n)
    [Module.Finite Γ(V,⊤) Γ((pushforward (A.baseChange V.ι).hom).obj
      ((A.baseChange V.ι).identityDivisorModule n),⊤)]
    [Module.Projective Γ(V,⊤) Γ((pushforward (A.baseChange V.ι).hom).obj
      ((A.baseChange V.ι).identityDivisorModule n),⊤)] :
    Module.Finite Γ(S,V) Γ((pushforward A.hom).obj (A.identityDivisorModule n),V) ∧
    Module.Projective Γ(S,V) Γ((pushforward A.hom).obj (A.identityDivisorModule n),V) := by
  let e := A.identityDivisorOpenSectionsSemilinearEquiv n V J
  exact ⟨Module.Finite.of_surjective e.toLinearMap e.surjective,
    Module.Projective.of_equiv e⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorOpenSectionsSemilinearEquiv
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorOpenSections_finite_projective
