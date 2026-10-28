import RequestProject.Vasiu.PartialLaurentShiftedMatrixRestriction

/-! Actual kernels of the localized, fixed-weight polynomial matrix form
restriction-compatible submodules. No freeness of a syzygy is assumed. -/
noncomputable section
universe u v w
namespace VasiuICM
variable (R : Type u) [CommRing R] {N : ℕ} {J K : Finset (Fin N)}
variable {ι : Type v} [Fintype ι] {κ : Type w} [Fintype κ]
variable (d : ι → ℤ) (e : κ → ℤ)
variable (f : (ι → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
  (κ → MvPolynomial (Fin N) R))
variable (hf : ∀ n x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d n →
  f x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e n)

theorem partialLaurentShiftedWeightRestriction_mem_ker (hJK : J ⊆ K)
    (n : ℤ) (x : partialLaurentShiftedWeight N J R d n)
    (hx : x ∈ (partialLaurentShiftedMatrixDegreeMap N J R d e f hf n).ker) :
    partialLaurentShiftedWeightRestriction R hJK d n x ∈
      (partialLaurentShiftedMatrixDegreeMap N K R d e f hf n).ker := by
  change partialLaurentShiftedMatrixDegreeMap N K R d e f hf n
    (partialLaurentShiftedWeightRestriction R hJK d n x) = 0
  have h := LinearMap.congr_fun
    (partialLaurentShiftedMatrixDegree_restriction R hJK d e f hf n) x
  change partialLaurentShiftedWeightRestriction R hJK e n
    (partialLaurentShiftedMatrixDegreeMap N J R d e f hf n x) =
    partialLaurentShiftedMatrixDegreeMap N K R d e f hf n
      (partialLaurentShiftedWeightRestriction R hJK d n x) at h
  rw [LinearMap.mem_ker] at hx
  rw [hx, map_zero] at h
  exact h.symm

def partialLaurentShiftedKernelRestriction (hJK : J ⊆ K) (n : ℤ) :
    (partialLaurentShiftedMatrixDegreeMap N J R d e f hf n).ker →ₗ[R]
      (partialLaurentShiftedMatrixDegreeMap N K R d e f hf n).ker :=
  LinearMap.codRestrict _
    ((partialLaurentShiftedWeightRestriction R hJK d n).comp
      (partialLaurentShiftedMatrixDegreeMap N J R d e f hf n).ker.subtype)
    (fun x => partialLaurentShiftedWeightRestriction_mem_ker R d e f hf hJK n
      x.val x.property)

@[simp] theorem partialLaurentShiftedKernelRestriction_apply
    (hJK : J ⊆ K) (n : ℤ)
    (x : (partialLaurentShiftedMatrixDegreeMap N J R d e f hf n).ker) :
    (partialLaurentShiftedKernelRestriction R d e f hf hJK n x).val =
      partialLaurentShiftedWeightRestriction R hJK d n x.val := rfl

theorem partialLaurentShiftedKernelRestriction_subtype
    (hJK : J ⊆ K) (n : ℤ) :
    (partialLaurentShiftedMatrixDegreeMap N K R d e f hf n).ker.subtype.comp
      (partialLaurentShiftedKernelRestriction R d e f hf hJK n) =
    (partialLaurentShiftedWeightRestriction R hJK d n).comp
      (partialLaurentShiftedMatrixDegreeMap N J R d e f hf n).ker.subtype := by
  rfl

end VasiuICM
#print axioms VasiuICM.partialLaurentShiftedKernelRestriction_subtype
