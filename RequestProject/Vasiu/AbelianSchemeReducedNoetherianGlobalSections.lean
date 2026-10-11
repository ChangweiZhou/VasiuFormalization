import RequestProject.Vasiu.AbelianSchemeIntegralGlobalSections
import RequestProject.Vasiu.SmoothSchemeGeometricallyReduced

/-! # Original global functions over reduced locally noetherian bases

Smoothness supplies reducedness of the original carrier. The established
field-point argument then shows that the literal structural pullback and
identity pullback on global functions are mutually inverse.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [AlgebraicGeometry.IsReduced S] [IsLocallyNoetherian S]

/-- Over a reduced locally noetherian base, restriction along the original
identity followed by structural pullback fixes every global function. -/
theorem globalSections_identity_pullback_comp_of_reduced_locallyNoetherian_base :
    A.one.appTop ≫ A.hom.appTop = 𝟙 _ := by
  letI : AlgebraicGeometry.IsReduced A.carrier :=
    smoothScheme_isReduced_of_reduced_locallyNoetherian_base A.hom
  ext g
  exact A.globalSections_eq_identity_pullback g

/-- The canonical equivalence of actual base and original-carrier global
functions over a reduced locally noetherian base. -/
def reducedLocallyNoetherianBaseGlobalSectionsRingEquiv :
    Γ(S, ⊤) ≃+* Γ(A.carrier, ⊤) where
  toFun := A.hom.appTop
  invFun := A.one.appTop
  left_inv := fun g => ConcreteCategory.congr_hom
    (show A.hom.appTop ≫ A.one.appTop = 𝟙 _ from by
      rw [← Scheme.Hom.comp_appTop, A.one_hom, Scheme.Hom.id_appTop]) g
  right_inv := fun g => ConcreteCategory.congr_hom
    A.globalSections_identity_pullback_comp_of_reduced_locallyNoetherian_base g
  map_mul' := A.hom.appTop.hom.map_mul
  map_add' := A.hom.appTop.hom.map_add

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.globalSections_identity_pullback_comp_of_reduced_locallyNoetherian_base
#print axioms VasiuICM.AbelianSchemeCore.reducedLocallyNoetherianBaseGlobalSectionsRingEquiv
