import RequestProject.Vasiu.AbelianSchemeReducedNoetherianGlobalSections
import RequestProject.Vasiu.AbelianSchemeIntegralSectionMaps

/-! # Original section maps over reduced locally noetherian bases

Every open of a reduced locally noetherian scheme remains reduced and
locally noetherian. Applying the global-functions equivalence to the actual
base change and transporting through the canonical restriction isomorphism
therefore identifies the literal structural section map on every open.
The argument includes empty opens without a separate case.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [AlgebraicGeometry.IsReduced S] [IsLocallyNoetherian S]

/-- The literal structural section map is bijective over every open of a
reduced locally noetherian base, with no nonempty-open hypothesis. -/
theorem app_bijective_of_reduced_locallyNoetherian_base (U : S.Opens) :
    Function.Bijective (A.hom.app U) := by
  letI : AlgebraicGeometry.IsReduced U.toScheme :=
    AlgebraicGeometry.isReduced_of_isOpenImmersion U.ι
  letI : IsLocallyNoetherian U.toScheme :=
    AlgebraicGeometry.isLocallyNoetherian_of_isOpenImmersion U.ι
  have hpb : Function.Bijective (CategoryTheory.Limits.pullback.snd A.hom U.ι).appTop :=
    (A.baseChange U.ι).reducedLocallyNoetherianBaseGlobalSectionsRingEquiv.bijective
  letI : IsIso (CategoryTheory.Limits.pullback.snd A.hom U.ι).appTop :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hpb
  have hres : IsIso (A.hom ∣_ U).appTop := by
    change IsIso ((CategoryTheory.Limits.pullback.snd A.hom U.ι).appTop ≫
      (pullbackRestrictIsoRestrict A.hom U).inv.appTop)
    infer_instance
  letI : IsIso (A.hom.app U) :=
    (morphismRestrict_appTop_isIso_iff A.hom U).mp hres
  exact ConcreteCategory.bijective_of_isIso (A.hom.app U)

/-- The canonical equivalence between actual section rings over every open
of a reduced locally noetherian base and its original full inverse image. -/
def reducedLocallyNoetherianBaseSectionsRingEquiv (U : S.Opens) :
    Γ(S, U) ≃+* Γ(A.carrier, A.hom ⁻¹ᵁ U) :=
  RingEquiv.ofBijective (A.hom.app U).hom
    (A.app_bijective_of_reduced_locallyNoetherian_base U)

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.app_bijective_of_reduced_locallyNoetherian_base
#print axioms VasiuICM.AbelianSchemeCore.reducedLocallyNoetherianBaseSectionsRingEquiv
