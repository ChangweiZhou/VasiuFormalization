import RequestProject.Vasiu.OrderedLaurentShiftedKernelCochain

/-! Literal images of the same polynomial matrix on the actual ordered
fixed-weight cochains, with their inherited differential. -/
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

abbrev OrderedLaurentImageTerm (m : ℕ) :=
  LinearMap.range (orderedLaurentShiftedMatrixTerm R N d e f hf n m)

theorem orderedLaurentDifferential_mem_image (m : ℕ)
    (s : OrderedLaurentImageTerm R N d e f hf n m) :
    orderedLaurentShiftedDifferential R N e n m s.val ∈
      OrderedLaurentImageTerm R N d e f hf n (m+1) := by
  obtain ⟨x,hx⟩ := s.property
  refine ⟨orderedLaurentShiftedDifferential R N d n m x,?_⟩
  rw [← hx]
  exact (LinearMap.congr_fun
    (orderedLaurentShiftedMatrixTerm_differential R N d e f hf n m) x).symm

def orderedLaurentImageDifferential (m : ℕ) :
    OrderedLaurentImageTerm R N d e f hf n m →ₗ[R]
      OrderedLaurentImageTerm R N d e f hf n (m+1) :=
  LinearMap.codRestrict _
    ((orderedLaurentShiftedDifferential R N e n m).comp
      (OrderedLaurentImageTerm R N d e f hf n m).subtype)
    (orderedLaurentDifferential_mem_image R N d e f hf n m)

theorem orderedLaurentImageDifferential_sq (m : ℕ)
    (s : OrderedLaurentImageTerm R N d e f hf n m) :
    orderedLaurentImageDifferential R N d e f hf n (m+1)
      (orderedLaurentImageDifferential R N d e f hf n m s) = 0 := by
  apply Subtype.ext
  exact orderedLaurentShiftedDifferential_sq R N e n m s.val

def orderedLaurentImageCochainComplex : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of
    (fun q => ModuleCat.of R (OrderedLaurentImageTerm R N d e f hf n (q+1)))
    (fun q => ModuleCat.ofHom (orderedLaurentImageDifferential R N d e f hf n (q+1)))
    (by intro q; apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
        exact orderedLaurentImageDifferential_sq R N d e f hf n (q+1) s)

def orderedLaurentImageCochainInclusion :
    orderedLaurentImageCochainComplex R N d e f hf n ⟶
      orderedLaurentShiftedCochainComplex R N e n :=
  CochainComplex.ofHom
    (fun q => ModuleCat.of R (OrderedLaurentImageTerm R N d e f hf n (q+1)))
    (fun q => ModuleCat.ofHom (orderedLaurentImageDifferential R N d e f hf n (q+1)))
    (by intro q; apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
        exact orderedLaurentImageDifferential_sq R N d e f hf n (q+1) s)
    (fun q => ModuleCat.of R (OrderedLaurentShiftedTerm R N e n (q+1)))
    (fun q => ModuleCat.ofHom (orderedLaurentShiftedDifferential R N e n (q+1)))
    (by intro q; apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
        exact orderedLaurentShiftedDifferential_sq R N e n (q+1) s)
    (fun q => ModuleCat.ofHom (OrderedLaurentImageTerm R N d e f hf n (q+1)).subtype)
    (by intro q; apply ModuleCat.hom_ext; rfl)

def orderedLaurentImageCochainProjection :
    orderedLaurentShiftedCochainComplex R N d n ⟶
      orderedLaurentImageCochainComplex R N d e f hf n :=
  CochainComplex.ofHom
    (fun q => ModuleCat.of R (OrderedLaurentShiftedTerm R N d n (q+1)))
    (fun q => ModuleCat.ofHom (orderedLaurentShiftedDifferential R N d n (q+1)))
    (by intro q; apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
        exact orderedLaurentShiftedDifferential_sq R N d n (q+1) s)
    (fun q => ModuleCat.of R (OrderedLaurentImageTerm R N d e f hf n (q+1)))
    (fun q => ModuleCat.ofHom (orderedLaurentImageDifferential R N d e f hf n (q+1)))
    (by intro q; apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
        exact orderedLaurentImageDifferential_sq R N d e f hf n (q+1) s)
    (fun q => ModuleCat.ofHom
      (orderedLaurentShiftedMatrixTerm R N d e f hf n (q+1)).rangeRestrict)
    (by
      intro q
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      apply Subtype.ext
      exact LinearMap.congr_fun
        (orderedLaurentShiftedMatrixTerm_differential R N d e f hf n (q+1)) s)

end VasiuICM
#print axioms VasiuICM.orderedLaurentImageCochainComplex
#print axioms VasiuICM.orderedLaurentImageCochainInclusion
#print axioms VasiuICM.orderedLaurentImageCochainProjection
