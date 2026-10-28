import RequestProject.Vasiu.OrderedLaurentShiftedKernelCochain
import RequestProject.Vasiu.PartialLaurentShiftedKernelSurjection

/-! The actual preceding polynomial matrix surjects onto the ordered kernel
complex, degree by degree and compatibly with the actual Cech differential. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] (N : ℕ)
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
variable (d : ι → ℤ) (e : κ → ℤ) (a : τ → ℤ)
variable (f : (ι → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
  (κ → MvPolynomial (Fin N) R))
variable (g : (κ → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
  (τ → MvPolynomial (Fin N) R))
variable (hf : ∀ n x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d n →
  f x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e n)
variable (hg : ∀ n x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e n →
  g x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) a n)
variable (hex : Function.Exact f g) (n : ℤ)

include hex in
theorem orderedLaurentShiftedMatrixTerm_exact (m : ℕ) :
    Function.Exact (orderedLaurentShiftedMatrixTerm R N d e f hf n m)
      (orderedLaurentShiftedMatrixTerm R N e a g hg n m) := by
  intro y
  constructor
  · intro hy
    have hyS : ∀ S : OrderedLaurentIndex N m,
        partialLaurentShiftedMatrixDegreeMap N (orderedLaurentCoordinateSet S)
          R e a g hg n (y S) = 0 := fun S => congrFun hy S
    have hpre : ∀ S : OrderedLaurentIndex N m, ∃ x,
        partialLaurentShiftedMatrixDegreeMap N (orderedLaurentCoordinateSet S)
          R d e f hf n x = y S := fun S =>
      (partialLaurentShiftedMatrixDegree_exact N (orderedLaurentCoordinateSet S)
        R d e a f g hf hg hex n (y S)).mp (hyS S)
    choose x hx using hpre
    exact ⟨x,funext hx⟩
  · rintro ⟨x,rfl⟩
    funext S
    exact (partialLaurentShiftedMatrixDegree_exact N (orderedLaurentCoordinateSet S)
      R d e a f g hf hg hex n).apply_apply_eq_zero (x S)

def orderedLaurentShiftedKernelSurjectionTerm (m : ℕ) :
    OrderedLaurentShiftedTerm R N d n m →ₗ[R]
      OrderedLaurentShiftedKernelTerm R N e a g hg n m :=
  LinearMap.codRestrict _ (orderedLaurentShiftedMatrixTerm R N d e f hf n m)
    (fun x => (orderedLaurentShiftedMatrixTerm_exact R N d e a f g hf hg hex n m).apply_apply_eq_zero x)

theorem orderedLaurentShiftedKernelSurjectionTerm_surjective (m : ℕ) :
    Function.Surjective (orderedLaurentShiftedKernelSurjectionTerm R N d e a f g hf hg hex n m) := by
  intro y
  obtain ⟨x,hx⟩ := (orderedLaurentShiftedMatrixTerm_exact R N d e a f g hf hg hex n m
    y.val).mp y.property
  exact ⟨x,Subtype.ext hx⟩

theorem orderedLaurentShiftedKernelSurjectionTerm_exact (m : ℕ) :
    Function.Exact (OrderedLaurentShiftedKernelTerm R N d e f hf n m).subtype
      (orderedLaurentShiftedKernelSurjectionTerm R N d e a f g hf hg hex n m) := by
  intro x
  rw [Subtype.ext_iff]
  exact LinearMap.exact_subtype_ker_map
    (orderedLaurentShiftedMatrixTerm R N d e f hf n m) x

def orderedLaurentShiftedKernelCochainSurjection :
    orderedLaurentShiftedCochainComplex R N d n ⟶
      orderedLaurentShiftedKernelCochainComplex R N e a g hg n :=
  CochainComplex.ofHom
    (fun q => ModuleCat.of R (OrderedLaurentShiftedTerm R N d n (q+1)))
    (fun q => ModuleCat.ofHom (orderedLaurentShiftedDifferential R N d n (q+1)))
    (by intro q; apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
        exact orderedLaurentShiftedDifferential_sq R N d n (q+1) s)
    (fun q => ModuleCat.of R (OrderedLaurentShiftedKernelTerm R N e a g hg n (q+1)))
    (fun q => ModuleCat.ofHom (orderedLaurentShiftedKernelDifferential R N e a g hg n (q+1)))
    (by intro q; apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
        exact orderedLaurentShiftedKernelDifferential_sq R N e a g hg n (q+1) s)
    (fun q => ModuleCat.ofHom
      (orderedLaurentShiftedKernelSurjectionTerm R N d e a f g hf hg hex n (q+1)))
    (by
      intro q
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact LinearMap.congr_fun
        (orderedLaurentShiftedMatrixTerm_differential R N d e f hf n (q+1)) x)

end VasiuICM
#print axioms VasiuICM.orderedLaurentShiftedKernelSurjectionTerm_surjective
#print axioms VasiuICM.orderedLaurentShiftedKernelCochainSurjection
