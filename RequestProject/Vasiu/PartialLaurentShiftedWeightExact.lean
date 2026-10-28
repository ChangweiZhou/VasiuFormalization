import RequestProject.Vasiu.PartialLaurentFiniteMatrixHomogeneity
import RequestProject.Vasiu.PartialLaurentFiniteMatrixExact
import RequestProject.Vasiu.HomogeneousFixedDegreeExact

/-! Fixed-weight exactness for actual localized finite polynomial matrices,
with the original coefficient-ring R module structures retained explicitly. -/
noncomputable section
universe u v w z
namespace VasiuICM
variable (N : ℕ) (J : Finset (Fin N)) (R : Type u) [CommRing R]
variable {ι : Type v} [Fintype ι] {κ : Type w} [Fintype κ]
variable {ι₂ : Type z} [Fintype ι₂]

def partialLaurentShiftedWeight (d : ι → ℤ) (n : ℤ) :
    Submodule R (ι → PartialLaurentRing N J R) where
  carrier := {x | ∀ j, x j ∈ partialLaurentWeightComponent N J R (n-d j)}
  zero_mem' := fun j => Submodule.zero_mem _
  add_mem' hx hy j := Submodule.add_mem _ (hx j) (hy j)
  smul_mem' r x hx j := Submodule.smul_mem _ r (hx j)

/-- The degree map is R-linear for the native Laurent coefficient action,
not an unlabelled additive restriction or a replaced scalar action. -/
def partialLaurentShiftedMatrixDegreeMap
    (d : ι → ℤ) (e : κ → ℤ)
    (f : (ι → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
      (κ → MvPolynomial (Fin N) R))
    (hf : ∀ n x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d n →
      f x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e n)
    (n : ℤ) : partialLaurentShiftedWeight N J R d n →ₗ[R]
      partialLaurentShiftedWeight N J R e n :=
  LinearMap.codRestrict _
    (((finiteMatrixCoefficientMap (MvPolynomial (Fin N) R)
      (PartialLaurentRing N J R) f).restrictScalars R).comp
      (partialLaurentShiftedWeight N J R d n).subtype)
    (fun x => partialLaurentFiniteMatrix_homogeneous N J R d e f hf n x x.property)

@[simp] theorem partialLaurentShiftedMatrixDegreeMap_apply
    (d : ι → ℤ) (e : κ → ℤ)
    (f : (ι → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
      (κ → MvPolynomial (Fin N) R))
    (hf : ∀ n x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d n →
      f x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e n)
    (n : ℤ) (x : partialLaurentShiftedWeight N J R d n) :
    (partialLaurentShiftedMatrixDegreeMap N J R d e f hf n x :
      κ → PartialLaurentRing N J R) =
      finiteMatrixCoefficientMap (MvPolynomial (Fin N) R) (PartialLaurentRing N J R) f x := rfl

theorem partialLaurentShiftedMatrixDegree_exact
    (d : ι → ℤ) (e : κ → ℤ) (a : ι₂ → ℤ)
    (f : (ι → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
      (κ → MvPolynomial (Fin N) R))
    (g : (κ → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
      (ι₂ → MvPolynomial (Fin N) R))
    (hf : ∀ n x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d n →
      f x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e n)
    (hg : ∀ n x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e n →
      g x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) a n)
    (hex : Function.Exact f g) (n : ℤ) :
    Function.Exact (partialLaurentShiftedMatrixDegreeMap N J R d e f hf n)
      (partialLaurentShiftedMatrixDegreeMap N J R e a g hg n) := by
  exact homogeneous_fixedDegree_exact
    (shiftedFreePiece (partialLaurentWeightComponent N J R) d)
    (shiftedFreePiece (partialLaurentWeightComponent N J R) e)
    (shiftedFreePiece (partialLaurentWeightComponent N J R) a)
    (finiteMatrixCoefficientMap (MvPolynomial (Fin N) R)
      (PartialLaurentRing N J R) f).toAddMonoidHom
    (finiteMatrixCoefficientMap (MvPolynomial (Fin N) R)
      (PartialLaurentRing N J R) g).toAddMonoidHom
    (partialLaurentFiniteMatrix_homogeneous N J R d e f hf)
    (partialLaurentFiniteMatrix_homogeneous N J R e a g hg)
    (partialLaurentFiniteMatrix_exact N J R f g hex) n

end VasiuICM
#print axioms VasiuICM.partialLaurentShiftedMatrixDegree_exact
