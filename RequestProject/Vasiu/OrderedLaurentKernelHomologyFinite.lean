import RequestProject.Vasiu.OrderedLaurentKernelShortExact
import RequestProject.Vasiu.OrderedLaurentKernelHomologyAboveBound
import RequestProject.Vasiu.OrderedLaurentShiftedCochainComparison
import RequestProject.Vasiu.PolynomialHomogeneousMatrixFinSyzygy

/-! A finite partial-syzygy argument for the actual kernel complex. The
induction decreases the remaining Cech length, not a projective dimension. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] [IsNoetherianRing R] (N : ℕ) (hN : 0 < N)

include hN in
theorem orderedLaurentKernelHomology_finite_bound (t : ℕ) :
    ∀ (q : ℕ), N-q ≤ t →
    ∀ (ι κ : Type) [Fintype ι] [Fintype κ]
      (d : ι → ℤ) (e : κ → ℤ)
      (f : (ι → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
        (κ → MvPolynomial (Fin N) R))
      (hf : ∀ n x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d n →
        f x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e n)
      (n : ℤ),
      Module.Finite R
        ((orderedLaurentShiftedKernelCochainComplex R N d e f hf n).homology q) := by
  induction t with
  | zero =>
      intro q hq ι κ _ _ d e f hf n
      exact orderedLaurentShiftedKernelHomology_finite_above R N d e f hf n (by omega)
  | succ t ih =>
      intro q hq ι κ _ _ d e f hf n
      by_cases hlarge : N ≤ q
      · exact orderedLaurentShiftedKernelHomology_finite_above R N d e f hf n hlarge
      · obtain ⟨m,a,g,hg,hgrange,hgf⟩ :=
          polynomialHomogeneousMatrix_exists_fin_syzygy (ι := ι) R N d e f hf
        let S := orderedLaurentKernelShortComplex R N a d e g f hg hf hgf n
        letI : Module.Finite R (S.X₁.homology (q+1)) :=
          ih (q+1) (by omega) (Fin m) ι a d g hg n
        letI : Module.Finite R (S.X₂.homology q) :=
          orderedLaurentShiftedCochain_homology_finite R N a n hN q
        exact cochainHomology_finite_dimensionShift S
          (orderedLaurentKernelShortComplex_shortExact R N a d e g f hg hf hgf n) q

include hN in
theorem orderedLaurentKernelHomology_finite
    {ι κ : Type} [Fintype ι] [Fintype κ]
    (d : ι → ℤ) (e : κ → ℤ)
    (f : (ι → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
      (κ → MvPolynomial (Fin N) R))
    (hf : ∀ n x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d n →
      f x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e n)
    (n : ℤ) (q : ℕ) :
    Module.Finite R
      ((orderedLaurentShiftedKernelCochainComplex R N d e f hf n).homology q) :=
  orderedLaurentKernelHomology_finite_bound R N hN (N-q) q le_rfl ι κ d e f hf n

end VasiuICM
#print axioms VasiuICM.orderedLaurentKernelHomology_finite_bound
#print axioms VasiuICM.orderedLaurentKernelHomology_finite
