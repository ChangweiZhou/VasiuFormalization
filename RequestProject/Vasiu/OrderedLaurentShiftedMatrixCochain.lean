import RequestProject.Vasiu.OrderedLaurentShiftedTerms

/-! A native cochain map from the same original polynomial matrix, using
its proved coordinate-restriction square rather than an assumed commutation. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] (N : ℕ)
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable (d : ι → ℤ) (e : κ → ℤ)
variable (f : (ι → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
  (κ → MvPolynomial (Fin N) R))
variable (hf : ∀ n x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d n →
  f x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e n)
variable (n : ℤ)

def orderedLaurentShiftedMatrixTerm (m : ℕ) :
    OrderedLaurentShiftedTerm R N d n m →ₗ[R]
      OrderedLaurentShiftedTerm R N e n m :=
  LinearMap.pi (fun S =>
    (partialLaurentShiftedMatrixDegreeMap N (orderedLaurentCoordinateSet S) R d e f hf n).comp
      (LinearMap.proj S))

@[simp] theorem orderedLaurentShiftedMatrixTerm_apply (m : ℕ)
    (s : OrderedLaurentShiftedTerm R N d n m) (S : OrderedLaurentIndex N m) :
    orderedLaurentShiftedMatrixTerm R N d e f hf n m s S =
      partialLaurentShiftedMatrixDegreeMap N (orderedLaurentCoordinateSet S) R d e f hf n (s S) := rfl

theorem orderedLaurentShiftedMatrixTerm_differential (m : ℕ) :
    (orderedLaurentShiftedDifferential R N e n m).comp
      (orderedLaurentShiftedMatrixTerm R N d e f hf n m) =
    (orderedLaurentShiftedMatrixTerm R N d e f hf n (m+1)).comp
      (orderedLaurentShiftedDifferential R N d n m) := by
  apply LinearMap.ext
  intro s
  funext S
  change orderedLaurentShiftedDifferential R N e n m
      (fun T => partialLaurentShiftedMatrixDegreeMap N (orderedLaurentCoordinateSet T)
        R d e f hf n (s T)) S =
    partialLaurentShiftedMatrixDegreeMap N (orderedLaurentCoordinateSet S) R d e f hf n
      (orderedLaurentShiftedDifferential R N d n m s S)
  rw [orderedLaurentShiftedDifferential_literal,orderedLaurentShiftedDifferential_literal,
    map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [map_zsmul]
  congr 1
  exact LinearMap.congr_fun
    (partialLaurentShiftedMatrixDegree_restriction R
      (orderedLaurentCoordinateSet_face_subset S k) d e f hf n)
    (s (orderedLaurentFace S k))

def orderedLaurentShiftedMatrixCochainMap :
    orderedLaurentShiftedCochainComplex R N d n ⟶
      orderedLaurentShiftedCochainComplex R N e n :=
  CochainComplex.ofHom
    (fun q => ModuleCat.of R (OrderedLaurentShiftedTerm R N d n (q+1)))
    (fun q => ModuleCat.ofHom (orderedLaurentShiftedDifferential R N d n (q+1)))
    (by intro q; apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
        exact orderedLaurentShiftedDifferential_sq R N d n (q+1) s)
    (fun q => ModuleCat.of R (OrderedLaurentShiftedTerm R N e n (q+1)))
    (fun q => ModuleCat.ofHom (orderedLaurentShiftedDifferential R N e n (q+1)))
    (by intro q; apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
        exact orderedLaurentShiftedDifferential_sq R N e n (q+1) s)
    (fun q => ModuleCat.ofHom (orderedLaurentShiftedMatrixTerm R N d e f hf n (q+1)))
    (by
      intro q
      apply ModuleCat.hom_ext
      exact orderedLaurentShiftedMatrixTerm_differential R N d e f hf n (q+1))

end VasiuICM
#print axioms VasiuICM.orderedLaurentShiftedMatrixTerm_differential
#print axioms VasiuICM.orderedLaurentShiftedMatrixCochainMap
