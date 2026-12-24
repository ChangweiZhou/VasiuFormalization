import RequestProject.Vasiu.IdentityPrincipalPartsStructuralKernel
import Mathlib.Algebra.Exact.Basic

/-! # The actual base-linear divisor section complex

The maps retain structural pullback, the original canonical divisor section,
and the original principal-parts projection on each whole base preimage.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

/-- The actual principal-parts projection with its base-open linear action. -/
def identityPrincipalPartsBaseProjection (n : ℕ) (V : S.Opens) :
    Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule n), V)
      →ₗ[Γ(S, V)]
        Γ((Scheme.Modules.pushforward A.hom).obj (A.identityPrincipalPartsModule n), V) :=
  (((Scheme.Modules.pushforward A.hom).map
    (A.identityPrincipalPartsProjection n)).val.app (op V)).hom

/-- Original base functions multiply the actual canonical divisor section. -/
def identityDivisorBaseConstants (n : ℕ) (V : S.Opens) :
    Γ(S, V) →ₗ[Γ(S, V)]
      Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule n), V) where
  toFun b := Scheme.Modules.Hom.app (A.unitToIdentityDivisor n)
    (A.hom ⁻¹ᵁ V) (A.hom.app V b)
  map_add' b c := by simp only [map_add]
  map_smul' b c := by
    change Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) (A.hom ⁻¹ᵁ V)
      (A.hom.app V (b * c)) =
        A.hom.app V b • Scheme.Modules.Hom.app (A.unitToIdentityDivisor n)
          (A.hom ⁻¹ᵁ V) (A.hom.app V c)
    rw [map_mul]
    exact Scheme.Modules.Hom.app_smul (A.unitToIdentityDivisor n) _ _

/-- Exactness is the proved original structural kernel, without a global-lift assumption. -/
theorem identityDivisorBaseSectionComplex_exact
    [SmoothOfRelativeDimension 1 A.hom] [AlgebraicGeometry.IsReduced S]
    [IsLocallyNoetherian S] (n : ℕ) (V : S.Opens) :
    Function.Exact (A.identityDivisorBaseConstants n V)
      (A.identityPrincipalPartsBaseProjection n V) := by
  intro z
  constructor
  · intro hz
    obtain ⟨b, hb, _⟩ := A.identityPrincipalPartsProjection_structural_kernel n V z hz
    exact ⟨b, hb⟩
  · rintro ⟨b, rfl⟩
    have h := ConcreteCategory.congr_hom
      (congrArg (fun f : (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) ⟶
          A.identityPrincipalPartsModule n => Scheme.Modules.Hom.app f (A.hom ⁻¹ᵁ V))
        (A.identityDivisorShortComplex n).zero) (A.hom.app V b)
    exact h

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identityDivisorBaseSectionComplex_exact
