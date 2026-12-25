import RequestProject.Conditional.VasiuAE3ActualSourceData
import RequestProject.Conditional.AE3PiSchematicClosure

set_option backward.isDefEq.respectTransparency false

/-!
# Connecting the corrected AE.3 source package to π-localized closure

`VasiuAE3ActualSourceData` already carries the reduced noetherian base and its
represented ambient group.  This module adds precisely the DVR, uniformizer,
faithfully-flat algebra structure, and generic subgroup used in §4.3.6(3), then
feeds them into the concrete contraction construction of
`AE3PiSchematicClosure`.

The closure ideal, its generic-fibre recovery, and its saturation are theorems.
Flatness of the generic subgroup and of the contracted quotient also derives
coideal descent, so closure flatness/reductivity is the remaining mathematical
boundary rather than a separately supplied Hopf condition.
-/

namespace VasiuICM

universe u

/-- The additional source objects needed to form the π-localized schematic
closure attached to an existing corrected-AE.3 package. -/
structure AE3PiClosureSource (D : VasiuAE3ActualSourceData.{u}) where
  O : Type u
  commRingO : CommRing O
  domainO : IsDomain O
  discreteValuationO : IsDiscreteValuationRing O
  π : O
  uniformizer : Irreducible π
  algebraOR : Algebra O D.R
  faithfullyFlatOR : Module.FaithfullyFlat O D.R
  /-- The subgroup `H'` over `R[1/π]`, represented by its Hopf ideal in the
  actual base change of the ambient group. -/
  genericIdeal : HopfIdeal (PiLocalizationBase.RPiLocalization O π D.R)
    (D.AmbientGroup.baseChange
      (PiLocalizationBase.RPiLocalization O π D.R)).Coord

attribute [instance] AE3PiClosureSource.commRingO
attribute [instance] AE3PiClosureSource.domainO
attribute [instance] AE3PiClosureSource.discreteValuationO
attribute [instance] AE3PiClosureSource.algebraOR
attribute [instance] AE3PiClosureSource.faithfullyFlatOR

namespace AE3PiClosureSource

variable {D : VasiuAE3ActualSourceData.{u}} (S : AE3PiClosureSource D)

/-- Regularity of the uniformizer on `R`, derived from faithful flatness. -/
theorem pi_mem_nonZeroDivisors :
    algebraMap S.O D.R S.π ∈ nonZeroDivisors D.R :=
  PiLocalizationBase.pi_mem_nonZeroDivisors_of_flat S.uniformizer.ne_zero D.R

/-- The concrete π-generic subgroup datum used by schematic contraction. -/
noncomputable def closureInput : PiGenericFibreSubgroupData.{u, u} :=
  PiGenericFibreSubgroupData.ofFlat S.O S.π S.uniformizer.ne_zero D.R
    D.AmbientGroup S.genericIdeal

/-- The schematic-closure ideal `O(G_R) ∩ I(H')`, constructed rather than
supplied as a field of the source package. -/
noncomputable def schematicClosureIdeal : Ideal D.AmbientGroup.Coord :=
  S.closureInput.contractedIdeal

/-- The constructed closure has exactly the prescribed π-localized generic
fibre. -/
theorem schematicClosure_genericFibre :
    Ideal.map (RingHomClass.toRingHom S.closureInput.toPiGeneric) S.schematicClosureIdeal
      = S.genericIdeal.toIdeal :=
  S.closureInput.map_contractedIdeal_eq

/-- The closure ideal is saturated with respect to every power of `π`. -/
theorem schematicClosure_saturated
    (s : Submonoid.powers (algebraMap S.O D.R S.π))
    (a : D.AmbientGroup.Coord) :
    (s : D.R) • a ∈ S.schematicClosureIdeal ↔
      a ∈ S.schematicClosureIdeal := by
  simpa [closureInput, schematicClosureIdeal] using!
    S.closureInput.smul_mem_contractedIdeal_iff s a

/-- The coordinate ring of the closure injects into that of its generic
fibre. -/
theorem closureQuotientMap_injective :
    Function.Injective S.closureInput.closureQuotientMap :=
  S.closureInput.closureQuotientMap_injective

/-- The Hopf-algebra condition needed to turn contraction into an actual closed
subgroup.  It can be constructed from the two flatness statements below. -/
abbrev HasHopfClosure : Prop := PiContractedClosureData S.closureInput

/-- The additional flatness condition used by Vasiu's uniqueness argument. -/
abbrev HasFlatClosure : Prop := PiFlatClosureGroupData S.closureInput

/-- Flatness of the prescribed generic subgroup over `R[1/π]`. -/
abbrev GenericFibreFlat : Prop :=
  Module.Flat S.closureInput.piBase
    (S.closureInput.piGenericGroup.Coord ⧸ S.genericIdeal.toIdeal)

/-- Construct the complete flat Hopf closure from flatness of the contracted
quotient and of the generic subgroup; no independent coideal witness remains. -/
noncomputable def flatClosureDataOfFlat
    (hclosure : Module.Flat D.R S.closureInput.closureQuotient)
    (hgeneric : S.GenericFibreFlat) : S.HasFlatClosure :=
  S.closureInput.flatClosureGroupDataOfFlat hclosure hgeneric

/-- Once coideal descent is supplied, the closure is an actual represented
closed subgroup of the ambient group. -/
noncomputable def closedSubgroup (h : S.HasHopfClosure) :
    D.AmbientGroup.ClosedSubgroup :=
  h.toClosedSubgroup

/-- Once coideal descent and flatness are supplied, the closure is the actual
flat affine group used in the corrected AE.3 argument. -/
noncomputable def flatClosureGroup (h : S.HasFlatClosure) :
    AffineGroupHopf.{u, u} D.R :=
  h.closureGroup

/-- Uniqueness among flat closed subschemes with the same π-localized generic
fibre. -/
theorem flatClosure_unique (I' : Ideal D.AmbientGroup.Coord)
    (hflat : Module.Flat D.R (D.AmbientGroup.Coord ⧸ I'))
    (hgen : Ideal.map (RingHomClass.toRingHom S.closureInput.toPiGeneric) I' = S.genericIdeal.toIdeal) :
    I' = S.schematicClosureIdeal := by
  exact PiFlatClosureGroupData.unique_of_same_generic_fibre
    (D := S.closureInput) I' hflat hgen

end AE3PiClosureSource
end VasiuICM
