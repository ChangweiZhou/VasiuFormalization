import RequestProject.Vasiu.CoefficientAdicCochainFunctor

/-! The generic native quotient functor applied to the SAME existing image
Cech complex, avoiding any replacement or reconstruction of its differential. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] (N : ℕ)
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable (d : ι → ℤ) (e : κ → ℤ)
variable (f : (ι → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
  (κ → MvPolynomial (Fin N) R))
variable (hf : ∀ q x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d q →
  f x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e q)
variable (q : ℤ) (I : Ideal R)

def orderedLaurentAdicImageCochainComplex (a : ℕ) : CochainComplex (ModuleCat R) ℕ :=
  coefficientAdicCochainQuotient R I (orderedLaurentImageCochainComplex R N d e f hf q) a

def orderedLaurentAdicImageTransition {a b : ℕ} (hab : a ≤ b) :
    orderedLaurentAdicImageCochainComplex R N d e f hf q I b ⟶
      orderedLaurentAdicImageCochainComplex R N d e f hf q I a :=
  coefficientAdicCochainTransition R I (orderedLaurentImageCochainComplex R N d e f hf q) hab

def orderedLaurentAdicShiftedCochainComplex (a : ℕ) : CochainComplex (ModuleCat R) ℕ :=
  coefficientAdicCochainQuotient R I (orderedLaurentShiftedCochainComplex R N e q) a

def orderedLaurentAdicImageInclusion (a : ℕ) :
    orderedLaurentAdicImageCochainComplex R N d e f hf q I a ⟶
      orderedLaurentAdicShiftedCochainComplex R N e q I a :=
  ((coefficientAdicQuotientFunctor R I a).mapHomologicalComplex (ComplexShape.up ℕ)).map
    (orderedLaurentImageCochainInclusion R N d e f hf q)

end VasiuICM
#print axioms VasiuICM.orderedLaurentAdicImageCochainComplex
#print axioms VasiuICM.orderedLaurentAdicImageTransition
#print axioms VasiuICM.orderedLaurentAdicImageInclusion
