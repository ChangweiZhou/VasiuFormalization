import RequestProject.Vasiu.PolynomialProjectiveOrderedCech
import RequestProject.Vasiu.PolynomialProjectiveCoordinateCover

/-! Actual global structure sections inject into the finite ordered Cech
zero-cocycles, by the native sheaf separatedness axiom and produced cover. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped BigOperators
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {N m : ℕ}

theorem orderedLaurentCoordinateSet_eq_finset (S : OrderedLaurentIndex N m) :
    orderedLaurentCoordinateSet S = S.val := by
  ext i
  rw [mem_tupleCoordinateSet]
  exact Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S i

variable (N : ℕ) (R : Type u) [CommRing R]
abbrev polynomialProjectiveOrderedOpen {m : ℕ} (S : OrderedLaurentIndex N m) :=
  Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin N) R)
    (partialLaurentDenominator N (orderedLaurentCoordinateSet S) R)

theorem polynomialProjectiveOrderedOpen_cover :
    (⨆ S : OrderedLaurentIndex N 1, polynomialProjectiveOrderedOpen N R S) = ⊤ := by
  apply top_unique
  rw [← polynomialProjectiveSpace_coordinate_cover N R]
  apply iSup_le
  intro i
  let S : OrderedLaurentIndex N 1 := ⟨{i},by simp⟩
  have heq : polynomialProjectiveOrderedOpen N R S =
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin N) R) (MvPolynomial.X i) := by
    simp [polynomialProjectiveOrderedOpen,orderedLaurentCoordinateSet_eq_finset,
      partialLaurentDenominator_eq_prod,S]
  rw [← heq]
  exact le_iSup (fun S : OrderedLaurentIndex N 1 => polynomialProjectiveOrderedOpen N R S) S

def polynomialProjectiveGlobalRestriction
    (z : Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin N) R),⊤)) :
    PolynomialProjectiveCechTerm N R 0 := fun S =>
  (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).presheaf.map
    (homOfLE (show polynomialProjectiveOrderedOpen N R S ≤ ⊤ from le_top)).op z

theorem polynomialProjective_restrictGlobal_comp
    {U V : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).Opens}
    (h : V ≤ U) (z : Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin N) R),⊤)) :
    (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).presheaf.map (homOfLE h).op
      ((Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).presheaf.map
        (homOfLE (show U ≤ ⊤ from le_top)).op z) =
    (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).presheaf.map
      (homOfLE (show V ≤ ⊤ from le_top)).op z := by
  rw [← CommRingCat.comp_apply,← Functor.map_comp]
  rfl

theorem polynomialProjectiveGlobalRestriction_cocycle
    (z : Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin N) R),⊤)) :
    polynomialProjectiveCechDifferential N R (polynomialProjectiveGlobalRestriction N R z) = 0 := by
  funext S
  simp only [polynomialProjectiveCechDifferential,polynomialProjectiveGlobalRestriction]
  change (∑ j : Fin 2, _) = (0 : Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin N) R),
    polynomialProjectiveOrderedOpen N R S))
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero,pow_zero,one_zsmul,Fin.val_one,pow_one,neg_one_zsmul]
  rw [polynomialProjective_restrictGlobal_comp,polynomialProjective_restrictGlobal_comp]
  exact add_neg_cancel _

theorem polynomialProjectiveGlobalRestriction_injective :
    Function.Injective (polynomialProjectiveGlobalRestriction N R) := by
  intro z w h
  apply (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).sheaf.eq_of_locally_eq'
    (polynomialProjectiveOrderedOpen N R (m := 1)) ⊤ (fun S => homOfLE le_top)
    (by rw [polynomialProjectiveOrderedOpen_cover])
  intro S
  exact congrFun h S

end VasiuICM
#print axioms VasiuICM.polynomialProjectiveGlobalRestriction_cocycle
#print axioms VasiuICM.polynomialProjectiveGlobalRestriction_injective
