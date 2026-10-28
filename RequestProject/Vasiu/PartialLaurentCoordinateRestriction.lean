import RequestProject.Vasiu.PartialLaurentExponentAlgebra

/-! Enlarging the inverted coordinate set preserves the literal exponent.
The resulting ring map commutes with the SAME polynomial structural map. -/
noncomputable section
universe u
namespace VasiuICM
variable {N : ℕ} {J K : Finset (Fin N)}

def partialLaurentExponentInclusion (hJK : J ⊆ K) :
    partialLaurentExponent N J →+ partialLaurentExponent N K where
  toFun e := ⟨e.val,by intro i hi; exact e.property i (fun h => hi (hJK h))⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem partialLaurentExponentInclusion_injective (hJK : J ⊆ K) :
    Function.Injective (partialLaurentExponentInclusion hJK) := by
  intro e f h
  exact Subtype.ext (congrArg (fun x : partialLaurentExponent N K => x.val) h)

variable (R : Type u) [CommRing R]
def partialLaurentCoordinateRestriction (hJK : J ⊆ K) :
    PartialLaurentRing N J R →ₐ[R] PartialLaurentRing N K R :=
  AddMonoidAlgebra.mapDomainAlgHom R R (partialLaurentExponentInclusion hJK)

theorem partialLaurentCoordinateRestriction_single (hJK : J ⊆ K)
    (e : partialLaurentExponent N J) (r : R) :
    partialLaurentCoordinateRestriction R hJK (AddMonoidAlgebra.single e r) =
      AddMonoidAlgebra.single (partialLaurentExponentInclusion hJK e) r :=
  AddMonoidAlgebra.mapDomain_single

theorem partialLaurentCoordinateRestriction_polynomial (hJK : J ⊆ K) :
    (partialLaurentCoordinateRestriction R hJK).comp (partialLaurentPolynomialMap N J R) =
      partialLaurentPolynomialMap N K R := by
  unfold partialLaurentCoordinateRestriction partialLaurentPolynomialMap
  rw [← AddMonoidAlgebra.mapDomainAlgHom_comp]
  rfl

theorem partialLaurentCoordinateRestriction_injective (hJK : J ⊆ K) :
    Function.Injective (partialLaurentCoordinateRestriction R hJK) :=
  AddMonoidAlgebra.mapDomain_injective (partialLaurentExponentInclusion_injective hJK)

end VasiuICM
#print axioms VasiuICM.partialLaurentCoordinateRestriction_polynomial
