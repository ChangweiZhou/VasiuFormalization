import RequestProject.Vasiu.OrderedLaurentShiftedMatrixCochain

/-! The actual kernel subcomplex of a localized homogeneous polynomial
matrix. Its terms are literal R-linear kernels, not free replacements. -/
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

abbrev OrderedLaurentShiftedKernelTerm (m : ℕ) :=
  (orderedLaurentShiftedMatrixTerm R N d e f hf n m).ker

theorem orderedLaurentShiftedDifferential_mem_kernel (m : ℕ)
    (s : OrderedLaurentShiftedKernelTerm R N d e f hf n m) :
    orderedLaurentShiftedDifferential R N d n m s.val ∈
      OrderedLaurentShiftedKernelTerm R N d e f hf n (m+1) := by
  change orderedLaurentShiftedMatrixTerm R N d e f hf n (m+1)
    (orderedLaurentShiftedDifferential R N d n m s.val) = 0
  have h := LinearMap.congr_fun
    (orderedLaurentShiftedMatrixTerm_differential R N d e f hf n m) s.val
  change orderedLaurentShiftedDifferential R N e n m
    (orderedLaurentShiftedMatrixTerm R N d e f hf n m s.val) =
    orderedLaurentShiftedMatrixTerm R N d e f hf n (m+1)
      (orderedLaurentShiftedDifferential R N d n m s.val) at h
  have hs : orderedLaurentShiftedMatrixTerm R N d e f hf n m s.val = 0 := s.property
  rw [hs,map_zero] at h
  exact h.symm

def orderedLaurentShiftedKernelDifferential (m : ℕ) :
    OrderedLaurentShiftedKernelTerm R N d e f hf n m →ₗ[R]
      OrderedLaurentShiftedKernelTerm R N d e f hf n (m+1) :=
  LinearMap.codRestrict _
    ((orderedLaurentShiftedDifferential R N d n m).comp
      (OrderedLaurentShiftedKernelTerm R N d e f hf n m).subtype)
    (orderedLaurentShiftedDifferential_mem_kernel R N d e f hf n m)

theorem orderedLaurentShiftedKernelDifferential_sq (m : ℕ)
    (s : OrderedLaurentShiftedKernelTerm R N d e f hf n m) :
    orderedLaurentShiftedKernelDifferential R N d e f hf n (m+1)
      (orderedLaurentShiftedKernelDifferential R N d e f hf n m s) = 0 := by
  apply Subtype.ext
  exact orderedLaurentShiftedDifferential_sq R N d n m s.val

def orderedLaurentShiftedKernelCochainComplex : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of
    (fun q => ModuleCat.of R (OrderedLaurentShiftedKernelTerm R N d e f hf n (q+1)))
    (fun q => ModuleCat.ofHom (orderedLaurentShiftedKernelDifferential R N d e f hf n (q+1)))
    (by
      intro q
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      exact orderedLaurentShiftedKernelDifferential_sq R N d e f hf n (q+1) s)

def orderedLaurentShiftedKernelCochainInclusion :
    orderedLaurentShiftedKernelCochainComplex R N d e f hf n ⟶
      orderedLaurentShiftedCochainComplex R N d n :=
  CochainComplex.ofHom
    (fun q => ModuleCat.of R (OrderedLaurentShiftedKernelTerm R N d e f hf n (q+1)))
    (fun q => ModuleCat.ofHom (orderedLaurentShiftedKernelDifferential R N d e f hf n (q+1)))
    (by intro q; apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
        exact orderedLaurentShiftedKernelDifferential_sq R N d e f hf n (q+1) s)
    (fun q => ModuleCat.of R (OrderedLaurentShiftedTerm R N d n (q+1)))
    (fun q => ModuleCat.ofHom (orderedLaurentShiftedDifferential R N d n (q+1)))
    (by intro q; apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
        exact orderedLaurentShiftedDifferential_sq R N d n (q+1) s)
    (fun q => ModuleCat.ofHom
      (OrderedLaurentShiftedKernelTerm R N d e f hf n (q+1)).subtype)
    (by intro q; apply ModuleCat.hom_ext; rfl)

end VasiuICM
#print axioms VasiuICM.orderedLaurentShiftedKernelCochainComplex
#print axioms VasiuICM.orderedLaurentShiftedKernelCochainInclusion
