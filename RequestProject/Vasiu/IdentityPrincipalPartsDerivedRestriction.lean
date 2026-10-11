import RequestProject.Vasiu.ModuleConnectingRestriction
import RequestProject.Vasiu.IdentityPrincipalPartsDerivedObstruction
import RequestProject.Vasiu.IdentityPrincipalPartsOpenDerivedObstruction

/-! # Original principal-parts obstruction and actual open restriction -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The original section restriction is the top section on its actual open subscheme. -/
theorem openRestrictionTopEquiv_restriction (M : X.Modules) (U : X.Opens)
    (s : Γ(M, ⊤)) :
    openRestrictionTopEquiv M U
      (M.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op s) =
        M.presheaf.map (homOfLE (show U.ι ''ᵁ ⊤ ≤ ⊤ from le_top)).op s := by
  change M.presheaf.map (eqToHom U.ι_image_top).op
    (M.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op s) = _
  rw [← CategoryTheory.comp_apply, ← M.presheaf.map_comp]
  rfl

end AlgebraicGeometry.Scheme.Modules

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- The genuine original obstruction restricts to the genuine obstruction on each open. -/
theorem identityPrincipalPartsDerivedObstruction_restrict
    (n : ℕ) (U : A.carrier.Opens) (z : Γ(A.identityPrincipalPartsModule n, ⊤)) :
    Scheme.Modules.moduleDerivedRestriction U.ι
      (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) 1
        (A.identityPrincipalPartsDerivedObstruction n z) =
      A.identityPrincipalPartsOpenDerivedObstruction n U
        ((A.identityPrincipalPartsModule n).presheaf.map
          (homOfLE (show U ≤ ⊤ from le_top)).op z) := by
  change Scheme.Modules.moduleDerivedRestriction U.ι _ 1
    (Scheme.Modules.sectionConnectingObstruction
      (A.identityDivisorShortComplex_shortExact n) z) =
    Scheme.Modules.sectionConnectingObstruction
      (A.identityDivisorOpenShortComplex_shortExact n U)
        (Scheme.Modules.openRestrictionTopEquiv _ U
          ((A.identityPrincipalPartsModule n).presheaf.map
            (homOfLE (show U ≤ ⊤ from le_top)).op z))
  rw [Scheme.Modules.sectionConnectingObstruction_restrict]
  erw [Scheme.Modules.openRestrictionTopEquiv_restriction
    (A.identityPrincipalPartsModule n) U z]
  rfl

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalPartsDerivedObstruction_restrict
