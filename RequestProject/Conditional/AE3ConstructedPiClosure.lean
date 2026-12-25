import RequestProject.Conditional.AE3PiClosureSource
import RequestProject.Conditional.AE3PiLocalizedGroup

set_option backward.isDefEq.respectTransparency false

/-!
# The constructed `H₀' → H'` input to π-localized schematic closure

This module connects the source-faithful localized group spine to the concrete
π-localized contraction library.  Starting with finite-free source data,
`PiLocalizedAE3Group.HPrime` already constructs `H'` by base change from
`H₀'`; consequently the generic Hopf ideal used for contraction must not be a
second source datum.

The two APIs do not yet use the same ambient group.  `HPrime` is a closed
subgroup of the represented general linear group constructed from
`FreeSourceData`, whereas `VasiuAE3ActualSourceData.AmbientGroup` is still an
independently packaged affine group.  The structure below records exactly the
remaining Target-O comparison: a bialgebra equivalence between their
π-localized coordinate Hopf algebras.  The generic ideal, closed subgroup, and
schematic-closure input are then constructions.
-/

namespace VasiuICM

universe u

open scoped TensorProduct PiLocalizationBase
open PiLocalizationBase PiLocalizedAE3Group

variable (D : VasiuAE3ActualSourceData.{u})
variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable (π : O) (hπ : Irreducible π)
variable [Algebra O D.R₀] [Algebra O D.R] [Algebra D.R₀ D.R]
variable [IsScalarTower O D.R₀ D.R]
variable [Module.FaithfullyFlat O D.R]
variable (M₀ : Type u) [AddCommGroup M₀] [Module D.R₀ M₀]
variable (G : PiLocalizedAE3Group.FreeSourceData O π D.R₀ M₀)

/-- The sole ambient-comparison boundary needed to feed the constructed
`H' = H₀' ×_{R₀[1/π]} R[1/π]` into the π-localized schematic-closure
construction attached to `D`.

No Hopf ideal or closed subgroup over `R[1/π]` is a field.  The algebra
structures are parameters of this adapter, as they already are for
`PiLocalizedAE3Group`; identifying the `R₀ → R` map with a strict
henselization belongs to the separate source-extension package. -/
structure AE3ConstructedPiClosureData where
  ambientGenericEquiv :
    (PiLocalizedAE3Group.AmbientPrime O π D.R₀ D.R M₀
      G.toSourceData).Coord ≃ₐc[RPiLocalization O π D.R]
    (D.AmbientGroup.baseChange (RPiLocalization O π D.R)).Coord

namespace AE3ConstructedPiClosureData

variable (C : AE3ConstructedPiClosureData D O π M₀ G)

/-- The generic Hopf ideal in the ambient expected by
`AE3PiClosureSource`, transported from the constructed subgroup `HPrime`.
It is not selectable by the caller. -/
noncomputable def genericIdeal :
    HopfIdeal (RPiLocalization O π D.R)
      (D.AmbientGroup.baseChange (RPiLocalization O π D.R)).Coord :=
  HopfIdeal.map C.ambientGenericEquiv.toBialgHom
    (PiLocalizedAE3Group.HPrime O π D.R₀ D.R M₀ G.toSourceData).ideal

omit [IsDomain O] [IsDiscreteValuationRing O]
  [Module.FaithfullyFlat O D.R] in
@[simp]
theorem genericIdeal_toIdeal :
    C.genericIdeal.toIdeal =
      Ideal.map C.ambientGenericEquiv.toBialgHom
        (PiLocalizedAE3Group.HPrime O π D.R₀ D.R M₀
          G.toSourceData).ideal.toIdeal :=
  rfl

/-- The constructed `H'`, now viewed as an actual closed subgroup of the
π-localized ambient carried by `D`. -/
noncomputable def genericSubgroup :
    (D.AmbientGroup.baseChange
      (RPiLocalization O π D.R)).ClosedSubgroup :=
  ⟨C.genericIdeal⟩

/-- Build the legacy contraction input without accepting an independently
chosen generic Hopf ideal. -/
noncomputable def toAE3PiClosureSource : AE3PiClosureSource D where
  O := O
  commRingO := inferInstance
  domainO := inferInstance
  discreteValuationO := inferInstance
  π := π
  uniformizer := hπ
  algebraOR := inferInstance
  faithfullyFlatOR := inferInstance
  genericIdeal := C.genericIdeal

@[simp]
theorem toAE3PiClosureSource_genericIdeal :
    (toAE3PiClosureSource (D := D) (O := O) (π := π) (M₀ := M₀)
      (G := G) (hπ := hπ) (C := C)).genericIdeal = C.genericIdeal :=
  rfl

/-- The concrete contraction datum whose generic subgroup is forced by
`FreeSourceData.H0Prime`. -/
noncomputable def closureInput : PiGenericFibreSubgroupData.{u, u} :=
  (toAE3PiClosureSource (D := D) (O := O) (π := π) (M₀ := M₀)
    (G := G) (hπ := hπ) (C := C)).closureInput

/-- The contracted ideal recovers precisely the transported ideal of the
constructed `HPrime`. -/
theorem closureInput_genericFibre :
    Ideal.map (closureInput (D := D) (O := O) (π := π) (M₀ := M₀)
        (G := G) (hπ := hπ) (C := C)).toPiGeneric.toRingHom
        (closureInput (D := D) (O := O) (π := π) (M₀ := M₀)
          (G := G) (hπ := hπ) (C := C)).contractedIdeal =
      C.genericIdeal.toIdeal := by
  exact (closureInput (D := D) (O := O) (π := π) (M₀ := M₀)
    (G := G) (hπ := hπ) (C := C)).map_contractedIdeal_eq

/-- The schematic-closure ideal obtained by contracting the constructed
`HPrime` ideal. -/
noncomputable def schematicClosureIdeal : Ideal D.AmbientGroup.Coord :=
  (closureInput (D := D) (O := O) (π := π) (M₀ := M₀)
    (G := G) (hπ := hπ) (C := C)).contractedIdeal

/-- The remaining coideal-descent condition for the contracted ideal.  This is
evidence about the constructed contraction, not another choice of subgroup. -/
abbrev HasHopfClosure : Prop :=
  PiContractedClosureData (closureInput (D := D) (O := O) (π := π)
    (M₀ := M₀) (G := G) (hπ := hπ) (C := C))

/-- Once coideal descent is proved, the contraction of the constructed
`HPrime` is an actual closed subgroup of `D.AmbientGroup`. -/
noncomputable def closedSubgroup
    (h : HasHopfClosure (D := D) (O := O) (π := π) (M₀ := M₀)
      (G := G) (hπ := hπ) (C := C)) :
    D.AmbientGroup.ClosedSubgroup :=
  h.toClosedSubgroup

@[simp]
theorem closedSubgroup_ideal
    (h : HasHopfClosure (D := D) (O := O) (π := π) (M₀ := M₀)
      (G := G) (hπ := hπ) (C := C)) :
    (closedSubgroup (D := D) (O := O) (π := π) (M₀ := M₀)
      (G := G) (hπ := hπ) (C := C) h).ideal.toIdeal =
        schematicClosureIdeal (D := D) (O := O) (π := π) (M₀ := M₀)
          (G := G) (hπ := hπ) (C := C) :=
  rfl

end AE3ConstructedPiClosureData

end VasiuICM
