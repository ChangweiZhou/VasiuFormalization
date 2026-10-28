import RequestProject.Vasiu.PartialLaurentShiftedMatrixRestriction
import RequestProject.Vasiu.OrderedLaurentWeightCochainComplex

/-! Actual ordered cochains valued in the fixed-weight pieces of a shifted
free polynomial module, with a literal coordinate reorder equivalence. -/
noncomputable section
universe u
open CategoryTheory
open scoped BigOperators
namespace VasiuICM
variable (R : Type u) [CommRing R] (N : ℕ)
variable {J : Type} [Fintype J] (d : J → ℤ) (n : ℤ)

abbrev OrderedLaurentShiftedTerm (m : ℕ) :=
  ∀ S : OrderedLaurentIndex N m,
    partialLaurentShiftedWeight N (orderedLaurentCoordinateSet S) R d n

def orderedLaurentShiftedTermEquiv (m : ℕ) :
    (∀ j : J, OrderedLaurentWeightTerm R N m (n-d j)) ≃ₗ[R]
      OrderedLaurentShiftedTerm R N d n m where
  toFun s S := ⟨fun j => (s j S).val,fun j => (s j S).property⟩
  invFun t j S := ⟨(t S).val j,(t S).property j⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def orderedLaurentShiftedDifferential (m : ℕ) :
    OrderedLaurentShiftedTerm R N d n m →ₗ[R]
      OrderedLaurentShiftedTerm R N d n (m+1) :=
  (orderedLaurentShiftedTermEquiv R N d n (m+1)).toLinearMap.comp
    ((LinearMap.pi (fun j =>
      (orderedLaurentWeightDifferential R N m (n-d j)).comp (LinearMap.proj j))).comp
      (orderedLaurentShiftedTermEquiv R N d n m).symm.toLinearMap)

theorem orderedLaurentShiftedDifferential_coordinate (m : ℕ)
    (s : OrderedLaurentShiftedTerm R N d n m)
    (S : OrderedLaurentIndex N (m+1)) (j : J) :
    (orderedLaurentShiftedDifferential R N d n m s S).val j =
      orderedLaurentDifferential R (fun T => (s T).val j) S := rfl

theorem orderedLaurentShiftedDifferential_literal (m : ℕ)
    (s : OrderedLaurentShiftedTerm R N d n m)
    (S : OrderedLaurentIndex N (m+1)) :
    orderedLaurentShiftedDifferential R N d n m s S =
      ∑ k : Fin (m+1), (-1:ℤ)^k.val •
        partialLaurentShiftedWeightRestriction R (orderedLaurentCoordinateSet_face_subset S k)
          d n (s (orderedLaurentFace S k)) := by
  apply Subtype.ext
  funext j
  simp only [orderedLaurentShiftedDifferential_coordinate,orderedLaurentDifferential,
    Submodule.coe_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k hk
  exact congrArg (fun x : J → PartialLaurentRing N (orderedLaurentCoordinateSet S) R => x j)
    (map_zsmul (partialLaurentShiftedWeight N (orderedLaurentCoordinateSet S) R d n).subtype.toAddMonoidHom
      ((-1:ℤ)^k.val)
      (partialLaurentShiftedWeightRestriction R (orderedLaurentCoordinateSet_face_subset S k)
        d n (s (orderedLaurentFace S k)))).symm

theorem orderedLaurentShiftedDifferential_sq (m : ℕ)
    (s : OrderedLaurentShiftedTerm R N d n m) :
    orderedLaurentShiftedDifferential R N d n (m+1)
      (orderedLaurentShiftedDifferential R N d n m s) = 0 := by
  funext S
  apply Subtype.ext
  funext j
  change orderedLaurentDifferential R
    (fun T => orderedLaurentDifferential R (fun U => (s U).val j) T) S = 0
  exact orderedLaurentDifferential_sq R (fun U => (s U).val j) S

def orderedLaurentShiftedCochainComplex : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of
    (fun q => ModuleCat.of R (OrderedLaurentShiftedTerm R N d n (q+1)))
    (fun q => ModuleCat.ofHom (orderedLaurentShiftedDifferential R N d n (q+1)))
    (by intro q; apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
        exact orderedLaurentShiftedDifferential_sq R N d n (q+1) s)

theorem orderedLaurentShiftedCochainComplex_d (q : ℕ) :
    (orderedLaurentShiftedCochainComplex R N d n).d q (q+1) =
      ModuleCat.ofHom (orderedLaurentShiftedDifferential R N d n (q+1)) := by
  apply CochainComplex.of_d

end VasiuICM
#print axioms VasiuICM.orderedLaurentShiftedTermEquiv
#print axioms VasiuICM.orderedLaurentShiftedDifferential_literal
#print axioms VasiuICM.orderedLaurentShiftedDifferential_sq
#print axioms VasiuICM.orderedLaurentShiftedCochainComplex
