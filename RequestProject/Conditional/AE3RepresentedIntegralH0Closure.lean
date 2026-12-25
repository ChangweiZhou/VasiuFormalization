import RequestProject.Conditional.AE3RepresentedPiClosure
import RequestProject.Conditional.AE3ContractedQuotientFlatness

set_option backward.isDefEq.respectTransparency false

/-!
# Integral represented closure of the source group H0'

The final strict-henselian descent stage needs the schematic closure of the
actual source group `H0'` inside `GL(M0)` over `R0`.  This module constructs
that closure directly.  Its ambient, generic comparison, transported Hopf
ideal, and contracted ideal are not fields of a descent boundary.

As in every pi-contracted closure, the only geometric step needed to turn the
ordinary contraction into a Hopf closed subgroup is flatness of its actual
coordinate quotient.  Generic flatness is transported directly from `H0'`.
-/

namespace VasiuICM

universe u

open scoped TensorProduct PiLocalizationBase
open PiLocalizationBase PiLocalizedAE3Group

namespace AE3RepresentedIntegralH0Closure

variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable (π : O) (hπ : Irreducible π)
variable (R₀ : Type u) [CommRing R₀] [Algebra O R₀]
variable [IsDomain R₀] [IsNoetherianRing R₀] [Module.Flat O R₀]
variable (M₀ : Type u) [AddCommGroup M₀] [Module R₀ M₀]
variable (G : PiLocalizedAE3Group.FreeSourceData O π R₀ M₀)

noncomputable local instance coordinateHopfR0 :
    HopfAlgebra R₀ (GeneralLinearCoordinate.Coordinate G.Index R₀) :=
  GeneralLinearCoordinate.hopfAlgebra G.Index R₀

noncomputable local instance coordinateHopfR0Pi :
    HopfAlgebra (R0PiLocalization O π R₀)
      (GeneralLinearCoordinate.Coordinate G.Index
        (R0PiLocalization O π R₀)) :=
  GeneralLinearCoordinate.hopfAlgebra G.Index (R0PiLocalization O π R₀)

/-- The integral represented source ambient `GL_Index/R0`. -/
noncomputable def integralAmbient0 : AffineGroupHopf R₀ :=
  GeneralLinearCoordinate.affineGroup G.Index R₀

/-- Canonical identification of its pi-localization with the represented
ambient containing the actual source subgroup `H0'`. -/
noncomputable def ambientGenericEquiv :
    ((integralAmbient0 O π R₀ M₀ G).baseChange
      (R0PiLocalization O π R₀)).Coord ≃ₐc[R0PiLocalization O π R₀]
      G.toSourceData.Ambient0.Coord :=
  GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv G.Index R₀
    (R0PiLocalization O π R₀)

/-- The actual `H0'` ideal, transported into the pi-localized fibre of the
integral represented ambient. -/
noncomputable def genericIdeal :
    HopfIdeal (R0PiLocalization O π R₀)
      ((integralAmbient0 O π R₀ M₀ G).baseChange
        (R0PiLocalization O π R₀)).Coord :=
  HopfIdeal.map (ambientGenericEquiv O π R₀ M₀ G).symm.toBialgHom
    G.H0Prime.ideal

omit [IsDomain O] [IsDiscreteValuationRing O] [IsDomain R₀]
  [IsNoetherianRing R₀] [Module.Flat O R₀] in
/-- Transporting the constructed generic ideal back through the canonical
ambient equivalence recovers the actual `H0'` ideal. -/
theorem map_genericIdeal_eq :
    HopfIdeal.map (ambientGenericEquiv O π R₀ M₀ G).toBialgHom
        (genericIdeal O π R₀ M₀ G) = G.H0Prime.ideal := by
  apply HopfIdeal.ext
  simp only [HopfIdeal.map_toIdeal, genericIdeal]
  change Ideal.map
    (RingHomClass.toRingHom (ambientGenericEquiv O π R₀ M₀ G).toAlgEquiv.toAlgHom)
    (Ideal.map
      (RingHomClass.toRingHom (ambientGenericEquiv O π R₀ M₀ G).symm.toAlgEquiv.toAlgHom)
      G.H0Prime.ideal.toIdeal) = G.H0Prime.ideal.toIdeal
  simpa using! Ideal.map_of_equiv
    (I := G.H0Prime.ideal.toIdeal)
    (ambientGenericEquiv O π R₀ M₀ G).symm.toAlgEquiv.toRingEquiv

/-- The contraction datum over `R0`, constructed without an ambient or ideal
supplier. -/
noncomputable def closureInput : PiGenericFibreSubgroupData :=
  PiGenericFibreSubgroupData.ofFlat O π hπ.ne_zero R₀
    (integralAmbient0 O π R₀ M₀ G) (genericIdeal O π R₀ M₀ G)

/-- The ordinary schematic-closure ideal of `H0'` over `R0`. -/
noncomputable def schematicClosureIdeal :
    Ideal (integralAmbient0 O π R₀ M₀ G).Coord :=
  (closureInput O π hπ R₀ M₀ G).contractedIdeal

omit [IsDiscreteValuationRing O] in
/-- Exact recovery of the transported `H0'` generic ideal. -/
theorem closureInput_genericFibre :
    Ideal.map (closureInput O π hπ R₀ M₀ G).toPiGeneric.toRingHom
        (schematicClosureIdeal O π hπ R₀ M₀ G) =
      (genericIdeal O π R₀ M₀ G).toIdeal :=
  (closureInput O π hπ R₀ M₀ G).map_contractedIdeal_eq

/-- Coideal descent for the actual integral contraction. -/
abbrev HasHopfClosure : Prop :=
  PiContractedClosureData (closureInput O π hπ R₀ M₀ G)

/-- The integral closure as an actual closed subgroup of represented
`GL_Index/R0`. -/
noncomputable def closedSubgroup
    (h : HasHopfClosure O π hπ R₀ M₀ G) :
    (integralAmbient0 O π R₀ M₀ G).ClosedSubgroup :=
  h.toClosedSubgroup

omit [IsDiscreteValuationRing O] in
/-- The constructed integral closed subgroup has exactly the prescribed
generic fibre `H0'` under the canonical represented ambient comparison. -/
theorem closedSubgroup_genericIdeal_eq
    (h : HasHopfClosure O π hπ R₀ M₀ G) :
    HopfIdeal.map (ambientGenericEquiv O π R₀ M₀ G).toBialgHom
      (((closedSubgroup O π hπ R₀ M₀ G h).baseChange
        (R0PiLocalization O π R₀)).ideal) = G.H0Prime.ideal := by
  apply HopfIdeal.ext
  simp only [HopfIdeal.map_toIdeal,
    AffineGroupHopf.ClosedSubgroup.baseChange_ideal, HopfIdeal.baseChange]
  change Ideal.map
    (RingHomClass.toRingHom (ambientGenericEquiv O π R₀ M₀ G).toAlgEquiv.toAlgHom)
    (Ideal.map (closureInput O π hπ R₀ M₀ G).toPiGeneric.toRingHom
      (schematicClosureIdeal O π hπ R₀ M₀ G)) = G.H0Prime.ideal.toIdeal
  rw [closureInput_genericFibre O π hπ R₀ M₀ G]
  exact congrArg HopfIdeal.toIdeal (map_genericIdeal_eq O π R₀ M₀ G)

/-- The transported generic quotient is the actual coordinate algebra of
`H0'`. -/
noncomputable def genericQuotientEquiv :
    G.H0Prime.toAffineGroup.Coord ≃ₐ[R0PiLocalization O π R₀]
      (closureInput O π hπ R₀ M₀ G).piGenericGroup.Coord ⧸
        (genericIdeal O π R₀ M₀ G).toIdeal := by
  apply Ideal.quotientEquivAlg G.H0Prime.ideal.toIdeal
    (genericIdeal O π R₀ M₀ G).toIdeal
    (ambientGenericEquiv O π R₀ M₀ G).symm.toAlgEquiv
  rfl

omit [IsDiscreteValuationRing O] in
/-- Flatness of `H0'` transports to the generic quotient of the integral
contraction. -/
theorem genericFibreFlat_of_H0PrimeFlat
    (h0 : AE3RepresentedPiClosure.H0PrimeFlat O π R₀ M₀ G) :
    Module.Flat (closureInput O π hπ R₀ M₀ G).piBase
      ((closureInput O π hπ R₀ M₀ G).piGenericGroup.Coord ⧸
        (genericIdeal O π R₀ M₀ G).toIdeal) :=
  @Module.Flat.of_linearEquiv (R0PiLocalization O π R₀)
    G.H0Prime.toAffineGroup.Coord
    ((closureInput O π hπ R₀ M₀ G).piGenericGroup.Coord ⧸
      (genericIdeal O π R₀ M₀ G).toIdeal) _ _ _ _ _ h0
    (genericQuotientEquiv O π hπ R₀ M₀ G).symm.toLinearEquiv

/-- Flatness of the actual contracted quotient completes the integral source
closure and derives its Hopf ideal. -/
noncomputable def flatClosureDataOfH0PrimeFlat
    (h0 : AE3RepresentedPiClosure.H0PrimeFlat O π R₀ M₀ G)
    (hclosure : Module.Flat R₀
      (closureInput O π hπ R₀ M₀ G).closureQuotient) :
    PiFlatClosureGroupData (closureInput O π hπ R₀ M₀ G) :=
  (closureInput O π hπ R₀ M₀ G).flatClosureGroupDataOfFlat hclosure
    (genericFibreFlat_of_H0PrimeFlat O π hπ R₀ M₀ G h0)

/-- Smoothness of the actual contracted quotient is one concrete sufficient
criterion for the integral source closure. -/
noncomputable def hasHopfClosureOfSmooth
    (h0 : AE3RepresentedPiClosure.H0PrimeFlat O π R₀ M₀ G)
    (hsmooth : Algebra.Smooth R₀
      (closureInput O π hπ R₀ M₀ G).closureQuotient) :
    HasHopfClosure O π hπ R₀ M₀ G :=
  (flatClosureDataOfH0PrimeFlat O π hπ R₀ M₀ G h0
    (PiContractedQuotientFlatness.flat_of_smooth
      (closureInput O π hπ R₀ M₀ G) hsmooth)).toPiContractedClosureData

end AE3RepresentedIntegralH0Closure

end VasiuICM
