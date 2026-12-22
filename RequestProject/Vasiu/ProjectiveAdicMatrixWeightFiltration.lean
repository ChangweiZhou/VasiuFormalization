import RequestProject.Vasiu.ProjectiveAdicMatrixWeightRange
import Mathlib.Algebra.Algebra.Operations

/-! Actual R-linear weight projections and extraction of coefficient ideal
multiples from the SAME localized matrix image. No finite Laurent-term or
completion assertion is used. -/
noncomputable section
universe u v w
namespace VasiuICM
variable (N : ℕ) (J : Finset (Fin N)) (R : Type u) [CommRing R]
variable {ι : Type v} [Fintype ι] {κ : Type w} [Fintype κ]

def partialLaurentShiftedWeightProjection (d : ι → ℤ) (n : ℤ) :
    (ι → PartialLaurentRing N J R) →ₗ[R] partialLaurentShiftedWeight N J R d n where
  toFun x := ⟨fun j => DirectSum.decompose (partialLaurentWeightComponent N J R)
    (x j) (n-d j),fun j => (DirectSum.decompose (partialLaurentWeightComponent N J R)
    (x j) (n-d j)).property⟩
  map_add' x y := by ext j; simp
  map_smul' r x := by
    apply Subtype.ext
    funext j
    change ((DirectSum.decompose (partialLaurentWeightComponent N J R)
      (r • x j) (n-d j) : partialLaurentWeightComponent N J R (n-d j)) :
        PartialLaurentRing N J R) =
      r • ((DirectSum.decompose (partialLaurentWeightComponent N J R)
        (x j) (n-d j) : partialLaurentWeightComponent N J R (n-d j)) :
          PartialLaurentRing N J R)
    rw [DirectSum.decompose_smul,DFinsupp.smul_apply]
    rfl

@[simp] theorem partialLaurentShiftedWeightProjection_of_mem
    (d : ι → ℤ) (n : ℤ) (x : partialLaurentShiftedWeight N J R d n) :
    partialLaurentShiftedWeightProjection N J R d n x = x := by
  apply Subtype.ext
  funext j
  exact DirectSum.decompose_of_mem_same (partialLaurentWeightComponent N J R) (x.property j)

theorem partialLaurentShiftedWeightProjection_matrix
    (d : ι → ℤ) (e : κ → ℤ)
    (f : (ι → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
      (κ → MvPolynomial (Fin N) R))
    (hf : ∀ n x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d n →
      f x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e n)
    (n : ℤ) (x : ι → PartialLaurentRing N J R) :
    partialLaurentShiftedMatrixDegreeMap N J R d e f hf n
        (partialLaurentShiftedWeightProjection N J R d n x) =
      partialLaurentShiftedWeightProjection N J R e n
        (finiteMatrixCoefficientMap (MvPolynomial (Fin N) R) (PartialLaurentRing N J R) f x) := by
  apply Subtype.ext
  exact homogeneousMap_decompose
    (shiftedFreePiece (partialLaurentWeightComponent N J R) d)
    (shiftedFreePiece (partialLaurentWeightComponent N J R) e)
    (finiteMatrixCoefficientMap (MvPolynomial (Fin N) R)
      (PartialLaurentRing N J R) f).toAddMonoidHom
    (partialLaurentFiniteMatrix_homogeneous N J R d e f hf) n x

/-- A coefficient-ideal multiple lying in the desired weight has an actual
coefficient-ideal multiple of homogeneous matrix images as its preimage. -/
theorem partialLaurentShiftedMatrixDegree_smul_range_of_full
    (d : ι → ℤ) (e : κ → ℤ)
    (f : (ι → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
      (κ → MvPolynomial (Fin N) R))
    (hf : ∀ n x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d n →
      f x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e n)
    (n : ℤ) (I : Ideal R) (y : partialLaurentShiftedWeight N J R e n)
    (hy : (y : κ → PartialLaurentRing N J R) ∈ I • LinearMap.range
      ((finiteMatrixCoefficientMap (MvPolynomial (Fin N) R)
        (PartialLaurentRing N J R) f).restrictScalars R)) :
    y ∈ I • LinearMap.range (partialLaurentShiftedMatrixDegreeMap N J R d e f hf n) := by
  let π := partialLaurentShiftedWeightProjection N J R e n
  have h : ∀ z, z ∈ I • LinearMap.range
      ((finiteMatrixCoefficientMap (MvPolynomial (Fin N) R)
        (PartialLaurentRing N J R) f).restrictScalars R) →
      π z ∈ I • LinearMap.range (partialLaurentShiftedMatrixDegreeMap N J R d e f hf n) := by
    intro z hz
    refine Submodule.smul_induction_on hz ?_ ?_
    · intro r hr z hz
      rw [map_smul]
      apply Submodule.smul_mem_smul hr
      obtain ⟨x,rfl⟩ := hz
      exact ⟨partialLaurentShiftedWeightProjection N J R d n x,
        partialLaurentShiftedWeightProjection_matrix N J R d e f hf n x⟩
    · intro a b ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb
  simpa only [π,partialLaurentShiftedWeightProjection_of_mem] using! h y hy

end VasiuICM
#print axioms VasiuICM.partialLaurentShiftedWeightProjection
#print axioms VasiuICM.partialLaurentShiftedMatrixDegree_smul_range_of_full
