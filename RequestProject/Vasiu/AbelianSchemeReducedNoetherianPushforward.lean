import RequestProject.Vasiu.AbelianSchemeReducedNoetherianSectionMaps

/-! # The original structural pushforward over an reduced locally noetherian base

The bijective maps on every actual open section assemble into an isomorphism
of the original structure presheaf with the pushforward of the original
carrier's structure presheaf. The forward natural transformation is exactly
the one stored in the original scheme morphism.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [AlgebraicGeometry.IsReduced S] [IsLocallyNoetherian S]

/-- The actual structure morphism on sheaves is an isomorphism over an
reduced locally noetherian base, as witnessed on all its original open-section components. -/
theorem structureMap_isIso_of_reduced_locallyNoetherian_base : IsIso A.hom.c := by
  letI (U : S.Opensᵒᵖ) : IsIso (A.hom.c.app U) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (A.app_bijective_of_reduced_locallyNoetherian_base U.unop)
  exact NatIso.isIso_of_isIso_app A.hom.c

/-- The canonical degree-zero structural pushforward isomorphism. -/
def reducedLocallyNoetherianStructurePushforwardIso :
    S.presheaf ≅ A.hom.base _* A.carrier.presheaf := by
  letI := A.structureMap_isIso_of_reduced_locallyNoetherian_base
  exact asIso A.hom.c

/-- The constructed isomorphism uses the original structural pullback on
every open; it is not an independently chosen equivalence. -/
theorem reducedLocallyNoetherianStructurePushforwardIso_hom_app (U : S.Opens) :
    A.reducedLocallyNoetherianStructurePushforwardIso.hom.app (Opposite.op U) = A.hom.app U := rfl

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.structureMap_isIso_of_reduced_locallyNoetherian_base
#print axioms VasiuICM.AbelianSchemeCore.reducedLocallyNoetherianStructurePushforwardIso
#print axioms VasiuICM.AbelianSchemeCore.reducedLocallyNoetherianStructurePushforwardIso_hom_app
