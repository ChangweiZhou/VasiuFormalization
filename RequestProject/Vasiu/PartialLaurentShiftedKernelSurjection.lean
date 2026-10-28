import RequestProject.Vasiu.PartialLaurentShiftedKernelRestriction

/-! A genuine degreewise short-exact row from two consecutive original
homogeneous polynomial matrices. All maps are the same localized maps. -/
noncomputable section
universe u v w z
namespace VasiuICM
variable (R : Type u) [CommRing R] (N : ℕ)
variable {ι : Type v} [Fintype ι] {κ : Type w} [Fintype κ]
variable {τ : Type z} [Fintype τ]
variable (d : ι → ℤ) (e : κ → ℤ) (a : τ → ℤ)
variable (f : (ι → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
  (κ → MvPolynomial (Fin N) R))
variable (g : (κ → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
  (τ → MvPolynomial (Fin N) R))
variable (hf : ∀ n x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d n →
  f x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e n)
variable (hg : ∀ n x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e n →
  g x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) a n)
variable (hex : Function.Exact f g)

def partialLaurentShiftedKernelSurjection (J : Finset (Fin N)) (n : ℤ) :
    partialLaurentShiftedWeight N J R d n →ₗ[R]
      (partialLaurentShiftedMatrixDegreeMap N J R e a g hg n).ker :=
  LinearMap.codRestrict _ (partialLaurentShiftedMatrixDegreeMap N J R d e f hf n)
    (fun x => (partialLaurentShiftedMatrixDegree_exact N J R d e a f g hf hg hex n).apply_apply_eq_zero x)

theorem partialLaurentShiftedKernelSurjection_surjective
    (J : Finset (Fin N)) (n : ℤ) :
    Function.Surjective (partialLaurentShiftedKernelSurjection R N d e a f g hf hg hex J n) := by
  intro y
  obtain ⟨x, hx⟩ := (partialLaurentShiftedMatrixDegree_exact N J R d e a f g hf hg hex n
    y.val).mp y.property
  exact ⟨x, Subtype.ext hx⟩

theorem partialLaurentShiftedKernelSurjection_exact
    (J : Finset (Fin N)) (n : ℤ) :
    Function.Exact (partialLaurentShiftedMatrixDegreeMap N J R d e f hf n).ker.subtype
      (partialLaurentShiftedKernelSurjection R N d e a f g hf hg hex J n) := by
  intro x
  change ((partialLaurentShiftedKernelSurjection R N d e a f g hf hg hex J n x) = 0) ↔ _
  rw [Subtype.ext_iff]
  exact LinearMap.exact_subtype_ker_map
    (partialLaurentShiftedMatrixDegreeMap N J R d e f hf n) x

theorem partialLaurentShiftedKernelSurjection_restriction
    {J K : Finset (Fin N)} (hJK : J ⊆ K) (n : ℤ) :
    (partialLaurentShiftedKernelRestriction R e a g hg hJK n).comp
      (partialLaurentShiftedKernelSurjection R N d e a f g hf hg hex J n) =
    (partialLaurentShiftedKernelSurjection R N d e a f g hf hg hex K n).comp
      (partialLaurentShiftedWeightRestriction R hJK d n) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact LinearMap.congr_fun
    (partialLaurentShiftedMatrixDegree_restriction R hJK d e f hf n) x

end VasiuICM
#print axioms VasiuICM.partialLaurentShiftedKernelSurjection_exact
#print axioms VasiuICM.partialLaurentShiftedKernelSurjection_restriction
