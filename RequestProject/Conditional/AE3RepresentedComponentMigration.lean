import RequestProject.Conditional.AE3RepresentedComponentPiClosure

set_option backward.isDefEq.respectTransparency false

/-!
# Migration of represented component closures

This module replaces the legacy four-field `ComponentClosureData` boundary by
the chartwise contractions constructed in `AE3RepresentedComponentPiClosure`.
Only the genuine Hopf coideal-descent evidence for each contracted ideal is
required.  The component ambients, closed subgroups, localized ambient
comparisons, and generic-ideal equalities are all derived.
-/

namespace VasiuICM

universe u

open scoped TensorProduct PiLocalizationBase
open PiLocalizationBase PiLocalizedAE3Group QuotientBaseGeometry
  ComponentAE3Groups

namespace AE3RepresentedComponentPiClosure

variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable (π : O) (hπ : Irreducible π)
variable (R₀ : Type u) [CommRing R₀] [Algebra O R₀]
variable (R : Type u) [CommRing R] [Algebra O R] [Algebra R₀ R]
variable [IsScalarTower O R₀ R] [IsReduced R] [IsNoetherianRing R]
variable [Module.FaithfullyFlat O R]
variable (M₀ : Type u) [AddCommGroup M₀] [Module R₀ M₀]
variable (G : PiLocalizedAE3Group.FreeSourceData O π R₀ M₀)
variable (Chart : Type u)
variable (I : ComponentIdealFamily R Chart)

/-- The legacy component package, now constructed from the represented
chartwise contractions.  Its sole premise is the actual coideal-descent
evidence for each contracted ideal. -/
noncomputable def toComponentClosureData
    (h : ∀ i, HasHopfClosure O π hπ R₀ R M₀ G Chart I i) :
    ComponentClosureData O π R₀ R M₀ Chart I G.toSourceData where
  LocalAmbient := integralAmbient O π R₀ R M₀ G Chart I
  HLocal := fun i => closedSubgroup O π hπ R₀ R M₀ G Chart I i (h i)
  ambientGenericEquiv := fun i =>
    (ambientGenericEquiv O π R₀ R M₀ G Chart I i).symm
  localGenericIdeal_eq := by
    intro i
    apply HopfIdeal.ext
    simp only [HopfIdeal.map_toIdeal, AffineGroupHopf.ClosedSubgroup.baseChange_ideal,
      HopfIdeal.baseChange]
    rw [closedSubgroup_ideal]
    change Ideal.map
      (RingHomClass.toRingHom (ambientGenericEquiv O π R₀ R M₀ G Chart I i).symm.toBialgHom)
      (Ideal.map (closureInput O π hπ R₀ R M₀ G Chart I i).toPiGeneric.toRingHom
        (schematicClosureIdeal O π hπ R₀ R M₀ G Chart I i)) = _
    rw [closureInput_genericFibre O π hπ R₀ R M₀ G Chart I i]
    rw [genericIdeal_toIdeal O π R₀ R M₀ G Chart I i]
    change Ideal.map
      (RingHomClass.toRingHom (ambientGenericEquiv O π R₀ R M₀ G Chart I i).symm.toAlgEquiv.toAlgHom)
      (Ideal.map
        (RingHomClass.toRingHom (ambientGenericEquiv O π R₀ R M₀ G Chart I i).toAlgEquiv.toAlgHom)
        (ComponentGenericGroup O π R₀ R M₀ Chart I G.toSourceData i).ideal.toIdeal) = _
    simpa using! Ideal.map_of_equiv
      (I := (ComponentGenericGroup O π R₀ R M₀ Chart I
        G.toSourceData i).ideal.toIdeal)
      (ambientGenericEquiv O π R₀ R M₀ G Chart I i).toAlgEquiv.toRingEquiv

/-- Construct the legacy component package from the two substantive flatness
inputs: flatness of `H₀'` and flatness of each contracted component quotient.
The Hopf coideal condition is derived by the π-closure theorem. -/
noncomputable def toComponentClosureDataOfFlat
    (h0 : AE3RepresentedPiClosure.H0PrimeFlat O π R₀ M₀ G)
    (hclosure : ∀ i, Module.Flat (chartBase R Chart I i)
      (closureInput O π hπ R₀ R M₀ G Chart I i).closureQuotient) :
    ComponentClosureData O π R₀ R M₀ Chart I G.toSourceData :=
  toComponentClosureData O π hπ R₀ R M₀ G Chart I fun i =>
    (flatClosureDataOfH0PrimeFlat O π hπ R₀ R M₀ G Chart I h0 i
      (hclosure i)).toPiContractedClosureData

end AE3RepresentedComponentPiClosure

end VasiuICM
