import RequestProject.Vasiu.AbelianSchemeFieldPointValues
import RequestProject.Vasiu.ReducedSchemePointDetection

/-! # Actual global functions of the original family over an integral base

The original identity retracts the structural pullback of global sections.
For the opposite composite, field-fibre constancy gives equality at every
field-valued point. Reducedness of the original carrier detects equality
of global functions. Smoothness supplies that reducedness for an integral
base. No cohomology or base-change conclusion is an input.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

/-- Global functions on a reduced original carrier come from the base by
pulling back their restriction along the original identity. -/
theorem globalSections_eq_identity_pullback
    [AlgebraicGeometry.IsReduced A.carrier] (g : Γ(A.carrier, ⊤)) :
    A.hom.appTop (A.one.appTop g) = g := by
  apply reducedScheme_globalSections_ext_fieldPoints A.carrier
  intro K _ x
  exact (ConcreteCategory.congr_hom (A.fieldPoint_appTop_eq_identity x) g).symm

/-- For the original abelian scheme over an integral base, the actual maps
on global functions induced by the structure map and identity are inverses. -/
theorem globalSections_identity_pullback_comp [AlgebraicGeometry.IsIntegral S] :
    A.one.appTop ≫ A.hom.appTop = 𝟙 _ := by
  letI : AlgebraicGeometry.IsReduced A.carrier :=
    smoothScheme_isReduced_of_integral_base A.hom
  ext g
  exact A.globalSections_eq_identity_pullback g

/-- The canonical ring equivalence between actual base and original-carrier
global functions over an integral base. -/
def integralBaseGlobalSectionsRingEquiv [AlgebraicGeometry.IsIntegral S] :
    Γ(S, ⊤) ≃+* Γ(A.carrier, ⊤) where
  toFun := A.hom.appTop
  invFun := A.one.appTop
  left_inv := fun g => ConcreteCategory.congr_hom
    (show A.hom.appTop ≫ A.one.appTop = 𝟙 _ from by
      rw [← Scheme.Hom.comp_appTop, A.one_hom, Scheme.Hom.id_appTop]) g
  right_inv := fun g => ConcreteCategory.congr_hom A.globalSections_identity_pullback_comp g
  map_mul' := A.hom.appTop.hom.map_mul
  map_add' := A.hom.appTop.hom.map_add

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.globalSections_eq_identity_pullback
#print axioms VasiuICM.AbelianSchemeCore.globalSections_identity_pullback_comp
#print axioms VasiuICM.AbelianSchemeCore.integralBaseGlobalSectionsRingEquiv
