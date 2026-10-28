import RequestProject.Vasiu.ProjectiveAdicMatrixUniformWeight
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Literal quotient-row transition control for the image of the same actual
fixed-weight Laurent matrix. The kernel of the high-level image quotient map
is killed by the original coefficient-adic transition to the lower level.
No Cech cohomology, inverse-limit exactness or formal-functions claim occurs. -/
noncomputable section
universe u v w
namespace VasiuICM

section ImageQuotient
variable {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup V] [Module R V]

/-- The literal I^n-image submodule, viewed inside the actual image. -/
def matrixImageAdicFiltration (F : M →ₗ[R] V) (I : Ideal R) (n : ℕ) :
    Submodule R (LinearMap.range F) :=
  (I ^ n • LinearMap.range F).comap (LinearMap.range F).subtype

abbrev MatrixImageAdicQuotient (F : M →ₗ[R] V) (I : Ideal R) (n : ℕ) :=
  LinearMap.range F ⧸ matrixImageAdicFiltration F I n

def matrixImageAdicInclusion (F : M →ₗ[R] V) (I : Ideal R) (n : ℕ) :
    MatrixImageAdicQuotient F I n →ₗ[R]
      V ⧸ (I ^ n • (⊤ : Submodule R V)) :=
  (matrixImageAdicFiltration F I n).mapQ (I ^ n • ⊤) (LinearMap.range F).subtype
    (by intro x hx; exact (Submodule.smul_mono le_rfl le_top) hx)

def matrixImageAdicTransition (F : M →ₗ[R] V) (I : Ideal R)
    {n m : ℕ} (hnm : n ≤ m) :
    MatrixImageAdicQuotient F I m →ₗ[R]
      MatrixImageAdicQuotient F I n :=
  Submodule.factor (by
    intro x hx
    exact (Submodule.smul_mono (Ideal.pow_le_pow_right hnm) le_rfl) hx)

theorem matrixImageAdicTransition_eq_zero_of_control
    (F : M →ₗ[R] V) (I : Ideal R) {n m : ℕ} (hnm : n ≤ m)
    (hcontrol : I ^ m • (⊤ : Submodule R V) ⊓ LinearMap.range F ≤
      I ^ n • LinearMap.range F)
    (z : MatrixImageAdicQuotient F I m)
    (hz : matrixImageAdicInclusion F I m z = 0) :
    matrixImageAdicTransition F I hnm z = 0 := by
  revert hz
  refine Submodule.Quotient.induction_on _ z ?_
  intro y hy
  have hyhigh : (y : V) ∈ I ^ m • (⊤ : Submodule R V) :=
    (Submodule.Quotient.mk_eq_zero _).mp hy
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact hcontrol ⟨hyhigh,y.property⟩

end ImageQuotient

variable (N : ℕ) (R : Type u) [CommRing R] [IsNoetherianRing R]
variable {ι : Type v} [Fintype ι] {κ : Type w} [Fintype κ]

theorem partialLaurentShiftedMatrixDegree_quotient_kernel_transition_zero
    (I : Ideal R) (d : ι → ℤ) (e : κ → ℤ)
    (f : (ι → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
      (κ → MvPolynomial (Fin N) R))
    (hf : ∀ q x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d q →
      f x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e q) :
    ∃ c : ℕ, ∀ (J : Finset (Fin N)) (q : ℤ) (n : ℕ),
      ∀ z : MatrixImageAdicQuotient (partialLaurentShiftedMatrixDegreeMap N J R d e f hf q) I (n+c),
        matrixImageAdicInclusion (partialLaurentShiftedMatrixDegreeMap N J R d e f hf q) I (n+c) z = 0 →
        matrixImageAdicTransition (partialLaurentShiftedMatrixDegreeMap N J R d e f hf q) I
          (Nat.le_add_right n c) z = 0 := by
  obtain ⟨c,hc⟩ := partialLaurentShiftedMatrixDegree_uniform_adic_control N R I d e f hf
  refine ⟨c,?_⟩
  intro J q n z hz
  exact matrixImageAdicTransition_eq_zero_of_control
    (partialLaurentShiftedMatrixDegreeMap N J R d e f hf q) I
    (Nat.le_add_right n c) (hc J q n) z hz

end VasiuICM
#print axioms VasiuICM.partialLaurentShiftedMatrixDegree_quotient_kernel_transition_zero
