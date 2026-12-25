import RequestProject.Conditional.AE3RepresentedPiClosure
import RequestProject.Conditional.AE3ComponentGroups
import RequestProject.Conditional.AE3ComponentPiRegularity
import RequestProject.Concrete.AffineGroupBaseChangeTower

set_option backward.isDefEq.respectTransparency false

/-!
# Represented componentwise π-localized closures

For every actual chart `R / I_i`, this module constructs a represented
`GL_G.Index` ambient and transports the already constructed component generic
subgroup into its π-localized fibre.  Contracting that Hopf ideal produces the
component schematic closure.  This construction is chartwise: it never
identifies a component contraction with base change of the global contraction.

The chart base is reduced because `I_i` is an intersection of minimal primes,
and the image of `π` is regular there by the component-regularity theorem.
Thus no flatness assumption on `R / I_i` over `O` is introduced.  Flatness of
the contracted quotient, and any desired reductivity predicate for the
resulting group, remain explicit component conditions.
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

/-- The actual component base `R / I_i`. -/
abbrev chartBase (i : Chart) : Type u := componentBase I.ideal i

/-- The component generic base `(R / I_i)[1/π]`. -/
noncomputable abbrev chartPiBase (i : Chart) : Type u :=
  componentPiLocalization O π I.ideal i

noncomputable local instance coordinateHopfR0Pi :
    HopfAlgebra (R0PiLocalization O π R₀)
      (GeneralLinearCoordinate.Coordinate G.Index
        (R0PiLocalization O π R₀)) :=
  GeneralLinearCoordinate.hopfAlgebra G.Index (R0PiLocalization O π R₀)

noncomputable local instance coordinateHopfRPi :
    HopfAlgebra (RPiLocalization O π R)
      (GeneralLinearCoordinate.Coordinate G.Index
        (RPiLocalization O π R)) :=
  GeneralLinearCoordinate.hopfAlgebra G.Index (RPiLocalization O π R)

noncomputable local instance coordinateHopfChart (i : Chart) :
    HopfAlgebra (chartBase R Chart I i)
      (GeneralLinearCoordinate.Coordinate G.Index (chartBase R Chart I i)) :=
  GeneralLinearCoordinate.hopfAlgebra G.Index (chartBase R Chart I i)

noncomputable local instance coordinateHopfChartPi (i : Chart) :
    HopfAlgebra (chartPiBase O π R Chart I i)
      (GeneralLinearCoordinate.Coordinate G.Index
        (chartPiBase O π R Chart I i)) :=
  GeneralLinearCoordinate.hopfAlgebra G.Index
    (chartPiBase O π R Chart I i)

/-- The represented integral ambient `GL_G.Index` over `R / I_i`. -/
noncomputable def integralAmbient (i : Chart) :
    AffineGroupHopf.{u, u} (chartBase R Chart I i) :=
  GeneralLinearCoordinate.affineGroup G.Index (chartBase R Chart I i)

/-- The constructed component generic ambient is canonically the localized
fibre of the represented chart ambient.

The comparison first cancels the intermediate `R[1/π]` base change, then
identifies both remaining scalar extensions with direct represented `GL` over
`(R / I_i)[1/π]`. -/
noncomputable def ambientGenericEquiv (i : Chart) :
    (ComponentGenericAmbient O π R₀ R M₀ Chart I G.toSourceData i).Coord
      ≃ₐc[chartPiBase O π R Chart I i]
    ((integralAmbient O π R₀ R M₀ G Chart I i).baseChange
      (chartPiBase O π R Chart I i)).Coord := by
  letI : Algebra (R0PiLocalization O π R₀)
      (chartPiBase O π R Chart I i) :=
    ((algebraMap (RPiLocalization O π R) (chartPiBase O π R Chart I i)).comp
      (algebraMap (R0PiLocalization O π R₀)
        (RPiLocalization O π R))).toAlgebra
  letI : IsScalarTower (R0PiLocalization O π R₀)
      (RPiLocalization O π R) (chartPiBase O π R Chart I i) :=
    IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  unfold ComponentGenericAmbient PiLocalizedAE3Group.AmbientPrime integralAmbient
  exact
    ((AffineGroupHopf.baseChangeTowerBialgEquiv
        (RPiLocalization O π R) (chartPiBase O π R Chart I i)
        G.toSourceData.Ambient0).trans
      (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv G.Index
        (R0PiLocalization O π R₀) (chartPiBase O π R Chart I i))).trans
      (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv G.Index
        (chartBase R Chart I i) (chartPiBase O π R Chart I i)).symm

/-- The actual constructed component subgroup ideal, transported into the
generic fibre of the represented chart ambient. -/
noncomputable def genericIdeal (i : Chart) :
    HopfIdeal (chartPiBase O π R Chart I i)
      ((integralAmbient O π R₀ R M₀ G Chart I i).baseChange
        (chartPiBase O π R Chart I i)).Coord :=
  HopfIdeal.map (ambientGenericEquiv O π R₀ R M₀ G Chart I i).toBialgHom
    (ComponentGenericGroup O π R₀ R M₀ Chart I G.toSourceData i).ideal

omit [IsDiscreteValuationRing O] [IsReduced R] [IsNoetherianRing R]
  [Module.FaithfullyFlat O R] in
@[simp]
theorem genericIdeal_toIdeal (i : Chart) :
    (genericIdeal O π R₀ R M₀ G Chart I i).toIdeal =
      Ideal.map
        (ambientGenericEquiv O π R₀ R M₀ G Chart I i).toBialgHom
        (ComponentGenericGroup O π R₀ R M₀ Chart I
          G.toSourceData i).ideal.toIdeal :=
  rfl

/-- The chartwise π-localized contraction input.  Reducedness and regularity
of `π` are derived from the actual component ideal family. -/
noncomputable def closureInput (i : Chart) : PiGenericFibreSubgroupData.{u, u} := by
  letI : IsReduced (chartBase R Chart I i) := I.isReduced_componentBase i
  exact
    { O := O
      π := π
      R := chartBase R Chart I i
      pi_mem_nonZeroDivisors :=
        I.pi_mem_nonZeroDivisors_componentBase hπ i
      ambient := integralAmbient O π R₀ R M₀ G Chart I i
      genericIdeal := genericIdeal O π R₀ R M₀ G Chart I i }

/-- The represented component schematic-closure ideal. -/
noncomputable def schematicClosureIdeal (i : Chart) :
    Ideal (integralAmbient O π R₀ R M₀ G Chart I i).Coord :=
  (closureInput O π hπ R₀ R M₀ G Chart I i).contractedIdeal

/-- Each component contraction recovers exactly its transported constructed
component generic subgroup. -/
theorem closureInput_genericFibre (i : Chart) :
    Ideal.map (closureInput O π hπ R₀ R M₀ G Chart I i).toPiGeneric.toRingHom
        (schematicClosureIdeal O π hπ R₀ R M₀ G Chart I i) =
      (genericIdeal O π R₀ R M₀ G Chart I i).toIdeal :=
  (closureInput O π hπ R₀ R M₀ G Chart I i).map_contractedIdeal_eq

/-- The chartwise coideal-descent condition. -/
abbrev HasHopfClosure (i : Chart) : Prop :=
  PiContractedClosureData (closureInput O π hπ R₀ R M₀ G Chart I i)

/-- The represented closed subgroup supplied by a chartwise Hopf contraction. -/
noncomputable def closedSubgroup (i : Chart)
    (h : HasHopfClosure O π hπ R₀ R M₀ G Chart I i) :
    (integralAmbient O π R₀ R M₀ G Chart I i).ClosedSubgroup :=
  h.toClosedSubgroup

@[simp]
theorem closedSubgroup_ideal (i : Chart)
    (h : HasHopfClosure O π hπ R₀ R M₀ G Chart I i) :
    (closedSubgroup O π hπ R₀ R M₀ G Chart I i h).ideal.toIdeal =
      schematicClosureIdeal O π hπ R₀ R M₀ G Chart I i :=
  rfl

/-- The component subgroup quotient agrees with the generic quotient used by
the chart contraction. -/
noncomputable def genericQuotientEquiv (i : Chart) :
    (ComponentGenericGroup O π R₀ R M₀ Chart I
        G.toSourceData i).toAffineGroup.Coord
      ≃ₐ[chartPiBase O π R Chart I i]
    ((closureInput O π hπ R₀ R M₀ G Chart I i).piGenericGroup.Coord ⧸
      (genericIdeal O π R₀ R M₀ G Chart I i).toIdeal) := by
  apply Ideal.quotientEquivAlg
    (ComponentGenericGroup O π R₀ R M₀ Chart I
      G.toSourceData i).ideal.toIdeal
    (genericIdeal O π R₀ R M₀ G Chart I i).toIdeal
    (ambientGenericEquiv O π R₀ R M₀ G Chart I i).toAlgEquiv
  rfl

/-- Generic flatness on every chart follows from flatness of `H₀'`: first
base-change to `R[1/π]`, then to `(R / I_i)[1/π]`, and finally transport the
component subgroup quotient across `genericQuotientEquiv`. -/
theorem genericFibreFlat_of_H0PrimeFlat
    (h0 : AE3RepresentedPiClosure.H0PrimeFlat O π R₀ M₀ G)
    (i : Chart) :
    Module.Flat (closureInput O π hπ R₀ R M₀ G Chart I i).piBase
      ((closureInput O π hπ R₀ R M₀ G Chart I i).piGenericGroup.Coord ⧸
        (genericIdeal O π R₀ R M₀ G Chart I i).toIdeal) := by
  have hHPrime : Module.Flat (RPiLocalization O π R)
      (PiLocalizedAE3Group.HPrime O π R₀ R M₀
        G.toSourceData).toAffineGroup.Coord :=
    AffineGroupHopf.ClosedSubgroup.baseChange_toAffineGroup_flat
      G.H0Prime (RPiLocalization O π R) h0
  have hComponent : Module.Flat (chartPiBase O π R Chart I i)
      (ComponentGenericGroup O π R₀ R M₀ Chart I
        G.toSourceData i).toAffineGroup.Coord := by
    unfold ComponentGenericGroup
    exact AffineGroupHopf.ClosedSubgroup.baseChange_toAffineGroup_flat
      (PiLocalizedAE3Group.HPrime O π R₀ R M₀ G.toSourceData)
      (chartPiBase O π R Chart I i) hHPrime
  exact @Module.Flat.of_linearEquiv (chartPiBase O π R Chart I i)
    (ComponentGenericGroup O π R₀ R M₀ Chart I
      G.toSourceData i).toAffineGroup.Coord
    ((closureInput O π hπ R₀ R M₀ G Chart I i).piGenericGroup.Coord ⧸
      (genericIdeal O π R₀ R M₀ G Chart I i).toIdeal)
    _ _ _ _ _ hComponent
    (genericQuotientEquiv O π hπ R₀ R M₀ G Chart I i).symm.toLinearEquiv

/-- Construct the complete flat component Hopf closure.  The remaining
component assumption is exactly flatness of the contracted quotient. -/
noncomputable def flatClosureDataOfH0PrimeFlat
    (h0 : AE3RepresentedPiClosure.H0PrimeFlat O π R₀ M₀ G)
    (i : Chart)
    (hclosure : Module.Flat (chartBase R Chart I i)
      (closureInput O π hπ R₀ R M₀ G Chart I i).closureQuotient) :
    PiFlatClosureGroupData
      (closureInput O π hπ R₀ R M₀ G Chart I i) :=
  (closureInput O π hπ R₀ R M₀ G Chart I i).flatClosureGroupDataOfFlat
    hclosure
    (genericFibreFlat_of_H0PrimeFlat O π hπ R₀ R M₀ G Chart I h0 i)

end AE3RepresentedComponentPiClosure

end VasiuICM
