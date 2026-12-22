import RequestProject.Reuse.RegularPrincipalIdealCoordinate

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (E : A) (hE : IsRegular E) (σ : A →+* A)

def regularPrincipalDividedFrobenius : (Ideal.span {E}) →ₛₗ[σ] A where
  toFun z := σ ((regularPrincipalIdealCoordinateEquiv A E hE).symm z)
  map_add' z w := by rw [map_add, map_add]
  map_smul' a z := by
    change σ ((regularPrincipalIdealCoordinateEquiv A E hE).symm (a • z)) =
      σ a * σ ((regularPrincipalIdealCoordinateEquiv A E hE).symm z)
    rw [map_smul]
    exact map_mul σ a _

theorem regularPrincipalDividedFrobenius_coordinate (a : A) :
    regularPrincipalDividedFrobenius A E hE σ (regularPrincipalIdealCoordinateEquiv A E hE a) = σ a := by
  change σ ((regularPrincipalIdealCoordinateEquiv A E hE).symm
    (regularPrincipalIdealCoordinateEquiv A E hE a)) = σ a
  rw [LinearEquiv.symm_apply_apply]

theorem regularPrincipalDividedFrobenius_generator :
    regularPrincipalDividedFrobenius A E hE σ (principalIdealGenerator A E) = 1 := by
  rw [← regularPrincipalIdealCoordinateEquiv_one A E hE, regularPrincipalDividedFrobenius_coordinate, map_one]

theorem regularPrincipalDividedFrobenius_relation (z : Ideal.span {E}) :
    σ (z : A) = σ E * regularPrincipalDividedFrobenius A E hE σ z := by
  change σ (z : A) = σ E * σ ((regularPrincipalIdealCoordinateEquiv A E hE).symm z)
  rw [← regularPrincipalIdealCoordinateEquiv_symm_mul A E hE z, map_mul, mul_comm]

theorem regularPrincipalDividedFrobenius_span_range :
    Submodule.span A (Set.range (regularPrincipalDividedFrobenius A E hE σ)) = ⊤ := by
  apply top_unique
  intro a ha
  have h1 : (1:A) ∈ Submodule.span A (Set.range (regularPrincipalDividedFrobenius A E hE σ)) :=
    Submodule.subset_span ⟨principalIdealGenerator A E, regularPrincipalDividedFrobenius_generator A E hE σ⟩
  simpa only [smul_eq_mul,mul_one] using!
    (Submodule.span A (Set.range (regularPrincipalDividedFrobenius A E hE σ))).smul_mem a h1

end VasiuICM
