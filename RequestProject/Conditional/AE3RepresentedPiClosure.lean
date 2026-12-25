import RequestProject.Conditional.AE3PiLocalizedGroup
import RequestProject.Conditional.AE3PiSchematicClosure
import RequestProject.Concrete.AffineGroupProperties

set_option backward.isDefEq.respectTransparency false

/-!
# Fully represented π-localized closure

This is the field-free closure path for Vasiu §4.3.6(3).  The integral
ambient is the represented general linear group attached to the basis index
of `FreeSourceData`.  Both generic ambients are canonically identified with
the direct represented `GL` over `R[1/π]`; their composite therefore replaces
the former caller-supplied ambient comparison.

The generic Hopf ideal, contraction input, and schematic closure are all
constructions.  Smoothness of `H₀'` supplies its coordinate flatness, which in
turn supplies generic flatness after base change.  Flatness of the integral
contracted quotient remains the sole separate closure-flatness hypothesis.
-/

namespace VasiuICM

universe u

open scoped TensorProduct PiLocalizationBase
open PiLocalizationBase PiLocalizedAE3Group

namespace AE3RepresentedPiClosure

variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable (π : O) (hπ : Irreducible π)
variable (R₀ : Type u) [CommRing R₀] [Algebra O R₀]
variable (R : Type u) [CommRing R] [Algebra O R] [Algebra R₀ R]
variable [IsScalarTower O R₀ R] [IsReduced R] [IsNoetherianRing R]
variable [Module.FaithfullyFlat O R]
variable (M₀ : Type u) [AddCommGroup M₀] [Module R₀ M₀]
variable (G : PiLocalizedAE3Group.FreeSourceData O π R₀ M₀)

noncomputable local instance coordinateHopfR0Pi :
    HopfAlgebra (R0PiLocalization O π R₀)
      (GeneralLinearCoordinate.Coordinate G.Index
        (R0PiLocalization O π R₀)) :=
  GeneralLinearCoordinate.hopfAlgebra G.Index (R0PiLocalization O π R₀)

noncomputable local instance coordinateHopfR :
    HopfAlgebra R (GeneralLinearCoordinate.Coordinate G.Index R) :=
  GeneralLinearCoordinate.hopfAlgebra G.Index R

noncomputable local instance coordinateHopfRPi :
    HopfAlgebra (RPiLocalization O π R)
      (GeneralLinearCoordinate.Coordinate G.Index
        (RPiLocalization O π R)) :=
  GeneralLinearCoordinate.hopfAlgebra G.Index (RPiLocalization O π R)

/-- The represented integral ambient `GL` attached to the finite index
`G.Index`. -/
noncomputable def integralAmbient : AffineGroupHopf.{u, u} R :=
  GeneralLinearCoordinate.affineGroup G.Index R

/-- The two generic ambient models are canonically the same represented
`GL_Index` over `R[1/π]`.

The first equivalence identifies the base change of `GL_Index/R₀[1/π]` with
the direct construction over `R[1/π]`; the inverse of the second identifies
that direct construction with the base change of `GL_Index/R`. -/
noncomputable def ambientGenericEquiv :
    (PiLocalizedAE3Group.AmbientPrime O π R₀ R M₀
      G.toSourceData).Coord ≃ₐc[RPiLocalization O π R]
    ((integralAmbient O π R₀ R M₀ G).baseChange
      (RPiLocalization O π R)).Coord :=
  (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv G.Index
    (R0PiLocalization O π R₀) (RPiLocalization O π R)).trans
  (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv G.Index R
    (RPiLocalization O π R)).symm

/-- The Hopf ideal of the constructed `H'`, transported into the generic
fibre of the constructed integral ambient. -/
noncomputable def genericIdeal :
    HopfIdeal (RPiLocalization O π R)
      ((integralAmbient O π R₀ R M₀ G).baseChange
        (RPiLocalization O π R)).Coord :=
  HopfIdeal.map (ambientGenericEquiv O π R₀ R M₀ G).toBialgHom
    (PiLocalizedAE3Group.HPrime O π R₀ R M₀ G.toSourceData).ideal

omit [IsDomain O] [IsDiscreteValuationRing O] [IsReduced R]
  [IsNoetherianRing R] [Module.FaithfullyFlat O R] in
@[simp]
theorem genericIdeal_toIdeal :
    (genericIdeal O π R₀ R M₀ G).toIdeal =
      Ideal.map (ambientGenericEquiv O π R₀ R M₀ G).toBialgHom
        (PiLocalizedAE3Group.HPrime O π R₀ R M₀
          G.toSourceData).ideal.toIdeal :=
  rfl

/-- The π-localized contraction input, constructed directly from the source
base, the represented integral ambient, and the transported `H'` ideal. -/
noncomputable def closureInput : PiGenericFibreSubgroupData.{u, u} :=
  PiGenericFibreSubgroupData.ofFlat O π hπ.ne_zero R
    (integralAmbient O π R₀ R M₀ G) (genericIdeal O π R₀ R M₀ G)

/-- The schematic-closure ideal obtained by contracting the represented
generic subgroup. -/
noncomputable def schematicClosureIdeal :
    Ideal (integralAmbient O π R₀ R M₀ G).Coord :=
  (closureInput O π hπ R₀ R M₀ G).contractedIdeal

-- Lean 4.31: the statement now references this instance, so it is no longer omitted.
/-- The contracted ideal has exactly the transported constructed `H'` as its
π-localized generic fibre. -/
theorem closureInput_genericFibre :
    Ideal.map (closureInput O π hπ R₀ R M₀ G).toPiGeneric.toRingHom
        (schematicClosureIdeal O π hπ R₀ R M₀ G) =
      (genericIdeal O π R₀ R M₀ G).toIdeal :=
  (closureInput O π hπ R₀ R M₀ G).map_contractedIdeal_eq

/-- The remaining coideal-descent condition on the constructed contraction. -/
abbrev HasHopfClosure : Prop :=
  PiContractedClosureData (closureInput O π hπ R₀ R M₀ G)

/-- Once coideal descent is available, the contraction is an actual closed
subgroup of the represented integral `GL`. -/
noncomputable def closedSubgroup
    (h : HasHopfClosure O π hπ R₀ R M₀ G) :
    (integralAmbient O π R₀ R M₀ G).ClosedSubgroup :=
  h.toClosedSubgroup

/-- Flatness of the actual coordinate algebra of `H₀'` over `R₀[1/π]`. -/
abbrev H0PrimeFlat : Prop :=
  Module.Flat (R0PiLocalization O π R₀) G.H0Prime.toAffineGroup.Coord

/-- Actual smoothness of the represented source group `H₀'`. -/
abbrev H0PrimeSmooth : Prop := G.H0Prime.toAffineGroup.IsSmooth

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- Smoothness of `H₀'` implies the exact coordinate-flatness hypothesis used
by the closure construction. -/
theorem H0PrimeFlat_of_smooth
    (hsmooth : Algebra.Smooth (R0PiLocalization O π R₀)
      G.H0Prime.toAffineGroup.Coord) :
    H0PrimeFlat O π R₀ M₀ G := by
  letI : Algebra.Smooth (R0PiLocalization O π R₀)
      G.H0Prime.toAffineGroup.Coord := hsmooth
  exact Algebra.Smooth.flat _ _

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- The group-level smoothness property supplies the source flatness used by
the represented closure construction. -/
theorem H0PrimeFlat_of_groupSmooth
    (hsmooth : H0PrimeSmooth O π R₀ M₀ G) :
    H0PrimeFlat O π R₀ M₀ G :=
  AffineGroupHopf.IsSmooth.isFlat hsmooth

/-- The coordinate quotient of the constructed `H'` agrees with the generic
quotient used by the contraction datum. -/
noncomputable def genericQuotientEquiv :
    (PiLocalizedAE3Group.HPrime O π R₀ R M₀
        G.toSourceData).toAffineGroup.Coord ≃ₐ[RPiLocalization O π R]
      (closureInput O π hπ R₀ R M₀ G).piGenericGroup.Coord ⧸
        (genericIdeal O π R₀ R M₀ G).toIdeal := by
  apply Ideal.quotientEquivAlg
    (PiLocalizedAE3Group.HPrime O π R₀ R M₀
      G.toSourceData).ideal.toIdeal
    (genericIdeal O π R₀ R M₀ G).toIdeal
    (ambientGenericEquiv O π R₀ R M₀ G).toAlgEquiv
  rfl

-- Lean 4.31: the statement now references this instance, so it is no longer omitted.
/-- Flatness of the constructed generic subgroup follows from flatness of
`H₀'` by the closed-subgroup base-change theorem and quotient transport. -/
theorem genericFibreFlat_of_H0PrimeFlat
    (h0 : H0PrimeFlat O π R₀ M₀ G) :
    Module.Flat (closureInput O π hπ R₀ R M₀ G).piBase
      ((closureInput O π hπ R₀ R M₀ G).piGenericGroup.Coord ⧸
        (genericIdeal O π R₀ R M₀ G).toIdeal) := by
  have hHPrime : Module.Flat (RPiLocalization O π R)
      (PiLocalizedAE3Group.HPrime O π R₀ R M₀
        G.toSourceData).toAffineGroup.Coord :=
    AffineGroupHopf.ClosedSubgroup.baseChange_toAffineGroup_flat
      G.H0Prime (RPiLocalization O π R) h0
  exact @Module.Flat.of_linearEquiv (RPiLocalization O π R)
    (PiLocalizedAE3Group.HPrime O π R₀ R M₀
      G.toSourceData).toAffineGroup.Coord
    ((closureInput O π hπ R₀ R M₀ G).piGenericGroup.Coord ⧸
      (genericIdeal O π R₀ R M₀ G).toIdeal) _ _ _ _ _ hHPrime
    (genericQuotientEquiv O π hπ R₀ R M₀ G).symm.toLinearEquiv

/-- Construct the complete flat Hopf closure.  Generic flatness is derived
from `H₀'`; the only remaining closure input is flatness of the integral
contracted quotient over `R`. -/
noncomputable def flatClosureDataOfH0PrimeFlat
    (h0 : H0PrimeFlat O π R₀ M₀ G)
    (hclosure : Module.Flat R
      (closureInput O π hπ R₀ R M₀ G).closureQuotient) :
    PiFlatClosureGroupData (closureInput O π hπ R₀ R M₀ G) :=
  (closureInput O π hπ R₀ R M₀ G).flatClosureGroupDataOfFlat hclosure
    (genericFibreFlat_of_H0PrimeFlat O π hπ R₀ R M₀ G h0)

end AE3RepresentedPiClosure

end VasiuICM
