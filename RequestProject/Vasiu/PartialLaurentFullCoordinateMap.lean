import RequestProject.Vasiu.OrderedLaurentWeightDifferentialLinear
import RequestProject.Vasiu.LaurentTopAlternatingCoefficient

/-! Exact coefficient inclusion into a chart where all coordinates are
inverted. Top ordered charts satisfy this condition by actual finite bijection. -/
noncomputable section
universe u
open scoped BigOperators
namespace VasiuICM
variable {N : ℕ} (R : Type u) [CommRing R]

def partialLaurentAllExponent (J : Finset (Fin N)) (hJ : J = Finset.univ) :
    (Fin N → ℤ) →+ partialLaurentExponent N J where
  toFun e := ⟨e,by intro i hi; simp [hJ] at hi⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def partialLaurentFullCoordinateMap (J : Finset (Fin N)) (hJ : J = Finset.univ) :
    AddMonoidAlgebra R (Fin N → ℤ) →ₐ[R] PartialLaurentRing N J R :=
  AddMonoidAlgebra.mapDomainAlgHom R R (partialLaurentAllExponent J hJ)

theorem partialLaurentFullCoordinateMap_coefficient (J : Finset (Fin N)) (hJ : J = Finset.univ)
    (p : AddMonoidAlgebra R (Fin N → ℤ)) (e : Fin N → ℤ) :
    -- Mathlib v4.34: Laurent rings are a structure; read coefficients through `.coeff`.
    partialLaurentCoefficient R J e (partialLaurentFullCoordinateMap R J hJ p) = p.coeff e := by
  have he : e = (partialLaurentAllExponent J hJ e).val := rfl
  rw [he,partialLaurentCoefficient_admissible]
  exact Finsupp.mapDomain_apply_of_injective (fun a b h => congrArg Subtype.val h) p.coeff e

theorem partialLaurentFullCoordinateMap_weight (J : Finset (Fin N)) (hJ : J = Finset.univ)
    (n : ℤ) (p : (Fin N → ℤ) →₀ R) (hp : ∀ e ∈ p.support, (∑ i, e i) = n) :
    partialLaurentFullCoordinateMap R J hJ (AddMonoidAlgebra.ofCoeff p) ∈
      partialLaurentWeightComponent N J R n := by
  intro e he
  have hne : partialLaurentCoefficient R J e.val
      (partialLaurentFullCoordinateMap R J hJ (AddMonoidAlgebra.ofCoeff p)) ≠ 0 := by
    rw [partialLaurentCoefficient_admissible]
    exact Finsupp.mem_support_iff.mp he
  rw [partialLaurentFullCoordinateMap_coefficient] at hne
  exact hp e.val (Finsupp.mem_support_iff.mpr hne)

theorem orderedLaurentTopCoordinateSet (S : OrderedLaurentIndex N N) :
    orderedLaurentCoordinateSet S = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro i
  have hsurj : Function.Surjective (orderedLaurentTuple N N S) :=
    (Set.powersetCard.ofFinEmbEquiv.symm S).injective.surjective_of_finite (Equiv.refl (Fin N))
  exact (mem_tupleCoordinateSet _ _).mpr (hsurj i)

end VasiuICM
#print axioms VasiuICM.partialLaurentFullCoordinateMap_coefficient
#print axioms VasiuICM.partialLaurentFullCoordinateMap_weight
#print axioms VasiuICM.orderedLaurentTopCoordinateSet
