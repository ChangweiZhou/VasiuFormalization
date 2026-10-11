import RequestProject.Vasiu.IdentityPrincipalPartsOpenDerivedScalar

/-! # The actual obstruction is linear over the original base-open ring

The target is the same Ext group on the whole original base preimage.
Its scalar action is restriction along the actual structural pullback and
the canonical top-open ring isomorphism. No cohomological rank is assumed.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- The actual first derived group on a whole original base preimage. -/
abbrev identityPrincipalPartsBaseDerivedH1 (V : S.Opens) : Type (u + 1) :=
  Ext.{u + 1} (C := (A.hom ⁻¹ᵁ V).toScheme.Modules)
    (SheafOfModules.unit (A.hom ⁻¹ᵁ V).toScheme.ringCatSheaf :
      (A.hom ⁻¹ᵁ V).toScheme.Modules)
    ((Scheme.Modules.restrictFunctor (A.hom ⁻¹ᵁ V).ι).obj
      (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules)) 1

instance identityPrincipalPartsBaseDerivedH1_module (V : S.Opens) :
    Module Γ(S, V) (A.identityPrincipalPartsBaseDerivedH1 V) :=
  Module.compHom _ (((A.hom ⁻¹ᵁ V).topIso.inv.hom).comp (A.hom.app V).hom)

/-- The constructed obstruction is linear for the actual base coefficient action. -/
def identityPrincipalPartsBaseDerivedLinear (n : ℕ) (V : S.Opens) :
    Γ((Scheme.Modules.pushforward A.hom).obj (A.identityPrincipalPartsModule n), V)
      →ₗ[Γ(S, V)] A.identityPrincipalPartsBaseDerivedH1 V where
  toFun z := A.identityPrincipalPartsOpenDerivedObstruction n (A.hom ⁻¹ᵁ V) z
  map_add' z w := _root_.map_add
    (A.identityPrincipalPartsOpenDerivedObstruction n (A.hom ⁻¹ᵁ V)) z w
  map_smul' r z := A.identityPrincipalPartsOpenDerivedObstruction_base_smul n V r z

@[simp] theorem identityPrincipalPartsBaseDerivedLinear_apply (n : ℕ) (V : S.Opens)
    (z : Γ((Scheme.Modules.pushforward A.hom).obj (A.identityPrincipalPartsModule n), V)) :
    A.identityPrincipalPartsBaseDerivedLinear n V z =
      A.identityPrincipalPartsOpenDerivedObstruction n (A.hom ⁻¹ᵁ V) z := rfl

/-- Its zero locus still means an actual positive-divisor section on the whole preimage. -/
theorem identityPrincipalPartsBaseDerivedLinear_eq_zero_iff (n : ℕ) (V : S.Opens)
    (z : Γ((Scheme.Modules.pushforward A.hom).obj (A.identityPrincipalPartsModule n), V)) :
    A.identityPrincipalPartsBaseDerivedLinear n V z = 0 ↔
      ∃ w : Γ(A.identityDivisorModule n, A.hom ⁻¹ᵁ V),
        Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) (A.hom ⁻¹ᵁ V) w = z :=
  A.identityPrincipalPartsOpenDerivedObstruction_eq_zero_iff n (A.hom ⁻¹ᵁ V) z

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalPartsBaseDerivedLinear
#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalPartsBaseDerivedLinear_eq_zero_iff
