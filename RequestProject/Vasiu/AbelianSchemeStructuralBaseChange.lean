import RequestProject.Vasiu.AbelianSchemeIntegralGlobalSections
import RequestProject.Vasiu.AbelianSchemeReducedNoetherianGlobalSections
import RequestProject.Vasiu.AbelianSchemeBaseChange

/-! # Actual base-change compatibility of structural global functions

The original pullback square commutes on actual global section rings.
Under the constructed structural equivalences, pullback on the total spaces
is precisely pullback on the bases. This covers integral bases and reduced
locally noetherian bases; it makes no higher-cohomology claim.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {S T : Scheme.{u}} (A : AbelianSchemeCore S) (g : T ⟶ S)

/-- The original pullback square commutes on the actual global section rings. -/
theorem baseChange_globalSections_naturality :
    A.hom.appTop ≫ (pullback.fst A.hom g).appTop =
      g.appTop ≫ (A.baseChange g).hom.appTop := by
  change A.hom.appTop ≫ (pullback.fst A.hom g).appTop =
    g.appTop ≫ (pullback.snd A.hom g).appTop
  rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, pullback.condition]

/-- In the canonical integral-base coordinates, actual total-space
pullback is exactly the base pullback. -/
theorem integralBaseChange_globalSections_coordinates
    [AlgebraicGeometry.IsIntegral S] [AlgebraicGeometry.IsIntegral T]
    (h : Γ(A.carrier, ⊤)) :
    ((A.baseChange g).integralBaseGlobalSectionsRingEquiv).symm
      ((pullback.fst A.hom g).appTop h) =
        g.appTop (A.integralBaseGlobalSectionsRingEquiv.symm h) := by
  obtain ⟨r, rfl⟩ := A.integralBaseGlobalSectionsRingEquiv.surjective h
  rw [RingEquiv.symm_apply_apply]
  apply (A.baseChange g).integralBaseGlobalSectionsRingEquiv.injective
  rw [RingEquiv.apply_symm_apply]
  exact ConcreteCategory.congr_hom (A.baseChange_globalSections_naturality g) r

/-- The same canonical compatibility holds for any morphism between
reduced locally noetherian bases. -/
theorem reducedNoetherianBaseChange_globalSections_coordinates
    [AlgebraicGeometry.IsReduced S] [IsLocallyNoetherian S]
    [AlgebraicGeometry.IsReduced T] [IsLocallyNoetherian T]
    (h : Γ(A.carrier, ⊤)) :
    ((A.baseChange g).reducedLocallyNoetherianBaseGlobalSectionsRingEquiv).symm
      ((pullback.fst A.hom g).appTop h) =
        g.appTop (A.reducedLocallyNoetherianBaseGlobalSectionsRingEquiv.symm h) := by
  obtain ⟨r, rfl⟩ := A.reducedLocallyNoetherianBaseGlobalSectionsRingEquiv.surjective h
  rw [RingEquiv.symm_apply_apply]
  apply (A.baseChange g).reducedLocallyNoetherianBaseGlobalSectionsRingEquiv.injective
  rw [RingEquiv.apply_symm_apply]
  exact ConcreteCategory.congr_hom (A.baseChange_globalSections_naturality g) r

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.baseChange_globalSections_naturality
#print axioms VasiuICM.AbelianSchemeCore.integralBaseChange_globalSections_coordinates
#print axioms VasiuICM.AbelianSchemeCore.reducedNoetherianBaseChange_globalSections_coordinates
