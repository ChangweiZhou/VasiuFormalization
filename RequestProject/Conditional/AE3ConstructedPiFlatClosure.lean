import RequestProject.Conditional.AE3ConstructedPiClosure

/-!
# Flat closure for the constructed `H₀' → H'`

This file removes the generic-flatness input from the constructed
π-localized closure adapter.  Flatness of `H₀'` is stated on its actual
coordinate algebra over `R₀[1/π]`; base change gives flatness of the
constructed `H'` over `R[1/π]`, and the ambient comparison transports it to
the generic quotient used by `AE3PiClosureSource`.

Thus the only flatness still supplied to the final closure constructor is
flatness of the integral contracted quotient over `R`.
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

namespace AE3ConstructedPiClosureData

variable (C : AE3ConstructedPiClosureData D O π M₀ G)

/-- Flatness hypothesis on the actual coordinate algebra of `H₀'` over
`R₀[1/π]`. -/
abbrev H0PrimeFlat : Prop :=
  Module.Flat (R0PiLocalization O π D.R₀) G.H0Prime.toAffineGroup.Coord

/-- The quotient coordinate algebra of the transported constructed subgroup
is the quotient used by the π-localized contraction input. -/
noncomputable def genericQuotientEquiv :
    (PiLocalizedAE3Group.HPrime O π D.R₀ D.R M₀
        G.toSourceData).toAffineGroup.Coord ≃ₐ[RPiLocalization O π D.R]
      (C.closureInput (hπ := hπ)).piGenericGroup.Coord ⧸
        (C.genericIdeal).toIdeal := by
  apply Ideal.quotientEquivAlg
    (PiLocalizedAE3Group.HPrime O π D.R₀ D.R M₀
      G.toSourceData).ideal.toIdeal
    C.genericIdeal.toIdeal C.ambientGenericEquiv.toAlgEquiv
  rfl

/-- Flatness of the constructed `H'` generic quotient follows from flatness
of `H₀'`: first by scalar extension, then across the quotient/base-change
comparison, and finally across the represented ambient comparison `C`. -/
theorem genericFibreFlat_of_H0PrimeFlat
    (h0 : H0PrimeFlat (D := D) (O := O) (π := π) (M₀ := M₀) G) :
    (C.toAE3PiClosureSource (hπ := hπ)).GenericFibreFlat := by
  have hHPrime : Module.Flat (RPiLocalization O π D.R)
      (PiLocalizedAE3Group.HPrime O π D.R₀ D.R M₀
        G.toSourceData).toAffineGroup.Coord := by
    exact AffineGroupHopf.ClosedSubgroup.baseChange_toAffineGroup_flat
      G.H0Prime (RPiLocalization O π D.R) h0
  exact @Module.Flat.of_linearEquiv (RPiLocalization O π D.R)
    (PiLocalizedAE3Group.HPrime O π D.R₀ D.R M₀
      G.toSourceData).toAffineGroup.Coord
    ((C.closureInput (hπ := hπ)).piGenericGroup.Coord ⧸
      C.genericIdeal.toIdeal) _ _ _ _ _ hHPrime
    (C.genericQuotientEquiv (hπ := hπ)).symm.toLinearEquiv

/-- Construct the complete flat Hopf closure.  Generic flatness is derived
from `H₀'`; the sole remaining external flatness input is that of the
integral contracted quotient over `R`. -/
noncomputable def flatClosureDataOfH0PrimeFlat
    (h0 : H0PrimeFlat (D := D) (O := O) (π := π) (M₀ := M₀) G)
    (hclosure : Module.Flat D.R
      (C.closureInput (hπ := hπ)).closureQuotient) :
    PiFlatClosureGroupData (C.closureInput (hπ := hπ)) :=
  (C.toAE3PiClosureSource (hπ := hπ)).flatClosureDataOfFlat hclosure
    (genericFibreFlat_of_H0PrimeFlat (D := D) (O := O) (π := π)
      (hπ := hπ) (M₀ := M₀) (G := G) (C := C) h0)

end AE3ConstructedPiClosureData

end VasiuICM
