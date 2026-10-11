import RequestProject.Vasiu.IdentityDivisorOpenShortExact
import RequestProject.Vasiu.ModuleSectionConnectingObstruction

/-! # The actual derived principal-parts obstruction on every original open

The Ext group is taken in module sheaves on the original open subscheme,
with coefficients in the literal restriction of the original unit sheaf.
The argument of the connecting map is the original principal-parts section.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- The actual connecting obstruction, retaining original sections on any open. -/
def identityPrincipalPartsOpenDerivedObstruction (n : ℕ) (U : A.carrier.Opens) :
    Γ(A.identityPrincipalPartsModule n, U) →+
      Ext.{u + 1} (C := U.toScheme.Modules) (SheafOfModules.unit U.toScheme.ringCatSheaf : U.toScheme.Modules)
        ((Scheme.Modules.restrictFunctor U.ι).obj
          (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules)) 1 :=
  (Scheme.Modules.sectionConnectingObstruction
      (A.identityDivisorOpenShortComplex_shortExact n U)).comp
    (Scheme.Modules.openRestrictionTopEquiv (A.identityPrincipalPartsModule n) U).toAddMonoidHom

/-- The actual derived class vanishes exactly for original global lifts on U. -/
theorem identityPrincipalPartsOpenDerivedObstruction_eq_zero_iff
    (n : ℕ) (U : A.carrier.Opens) (z : Γ(A.identityPrincipalPartsModule n, U)) :
    A.identityPrincipalPartsOpenDerivedObstruction n U z = 0 ↔
      ∃ w : Γ(A.identityDivisorModule n, U),
        Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U w = z := by
  let EL := Scheme.Modules.openRestrictionTopEquiv (A.identityDivisorModule n) U
  let EP := Scheme.Modules.openRestrictionTopEquiv (A.identityPrincipalPartsModule n) U
  change Scheme.Modules.sectionConnectingObstruction
    (A.identityDivisorOpenShortComplex_shortExact n U) (EP z) = 0 ↔ _
  rw [Scheme.Modules.sectionConnectingObstruction_eq_zero_iff]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨w, rfl⟩ := EL.surjective v
    refine ⟨w, EP.injective ?_⟩
    exact (Scheme.Modules.openRestrictionTopEquiv_naturality
      (A.identityPrincipalPartsProjection n) U w).trans hv
  · rintro ⟨w, hw⟩
    refine ⟨EL w, ?_⟩
    exact (Scheme.Modules.openRestrictionTopEquiv_naturality
      (A.identityPrincipalPartsProjection n) U w).symm.trans (congrArg EP hw)

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalPartsOpenDerivedObstruction
#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalPartsOpenDerivedObstruction_eq_zero_iff
