import RequestProject.Vasiu.CoefficientTensorCompletionTwoRow
import RequestProject.Vasiu.CoefficientTensorCompletionZeroTerm
import RequestProject.Vasiu.OrderedLaurentSyzygyCompletedShortExact
import RequestProject.Vasiu.OrderedLaurentKernelHomologyAboveBound
import RequestProject.Vasiu.PolynomialHomogeneousMatrixFinSyzygy

/-! The actual bounded polynomial-syzygy induction for canonical theta.
The canonical FREE comparison is an explicit premise, still to be joined
with the actual free representative computations. Two actual presentations
per degree supply the same-degree epi needed by the native LES criterion.
No finite free resolution and no Cech differential strictness are assumed. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits
namespace VasiuICM
variable (R : Type u) [CommRing R] [IsNoetherianRing R] (N : ℕ) (I : Ideal R)

variable (hfree : ∀ (ι : Type) [Fintype ι] (d : ι → ℤ) (n : ℤ) (q : ℕ),
  IsIso (HomologicalComplex.homologyMap (coefficientTensorToCompletedCochain R I
    (orderedLaurentShiftedCochainComplex R N d n)) q))

include hfree

theorem orderedLaurentKernel_theta_isIso_bound (t : ℕ) :
    ∀ (q : ℕ), N-q ≤ t →
    ∀ (ι κ : Type) [Fintype ι] [Fintype κ]
      (d : ι → ℤ) (e : κ → ℤ)
      (f : (ι → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
        (κ → MvPolynomial (Fin N) R))
      (hf : ∀ n x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d n →
        f x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e n)
      (n : ℤ),
      IsIso (HomologicalComplex.homologyMap (coefficientTensorToCompletedCochain R I
        (orderedLaurentShiftedKernelCochainComplex R N d e f hf n)) q) := by
  have habove : ∀ (q : ℕ), N ≤ q →
      ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (d : ι → ℤ) (e : κ → ℤ)
      (f : (ι → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
        (κ → MvPolynomial (Fin N) R))
      (hf : ∀ n x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d n →
        f x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e n) (n : ℤ),
      IsIso (HomologicalComplex.homologyMap (coefficientTensorToCompletedCochain R I
        (orderedLaurentShiftedKernelCochainComplex R N d e f hf n)) q) := by
    intro q hq ι κ _ _ d e f hf n
    let C := orderedLaurentShiftedKernelCochainComplex R N d e f hf n
    letI : Subsingleton (C.X q) := ⟨fun x y =>
      (orderedLaurentShiftedKernelTerm_eq_zero R N d e f hf n (by omega) x).trans
        (orderedLaurentShiftedKernelTerm_eq_zero R N d e f hf n (by omega) y).symm⟩
    exact coefficientTensorCompletion_homologyMap_isIso_of_zero_term R I C q
      (ModuleCat.isZero_of_subsingleton (C.X q))
  induction t with
  | zero =>
      intro q hq ι κ _ _ d e f hf n
      exact habove q (by omega) ι κ d e f hf n
  | succ t ih =>
      intro q hq ι κ _ _ d e f hf n
      by_cases hlarge : N ≤ q
      · exact habove q hlarge ι κ d e f hf n
      · obtain ⟨m,a,g,hg,hgrange,hgf⟩ :=
          polynomialHomogeneousMatrix_exists_fin_syzygy (ι := ι) R N d e f hf
        obtain ⟨l,b,h,hh,hhrange,hhg⟩ :=
          polynomialHomogeneousMatrix_exists_fin_syzygy (ι := Fin m) R N a d g hg
        let S := orderedLaurentKernelShortComplex R N a d e g f hg hf hgf n
        let T := orderedLaurentKernelShortComplex R N b a d h g hh hg hhg n
        have hS : S.ShortExact :=
          orderedLaurentKernelShortComplex_shortExact R N a d e g f hg hf hgf n
        have hT : T.ShortExact :=
          orderedLaurentKernelShortComplex_shortExact R N b a d h g hh hg hhg n
        have hSc := orderedLaurentKernelShortComplex_completed_shortExact
          R N a d e g f hg hf hgf n I
        have hTc := orderedLaurentKernelShortComplex_completed_shortExact
          R N b a d h g hh hg hhg n I
        have hA := ih (q+1) (by omega) (Fin m) ι a d g hg n
        have hD := ih (q+1) (by omega) (Fin l) (Fin m) b a h hh n
        letI : IsIso (HomologicalComplex.homologyMap
            (coefficientTensorToCompletedCochain R I S.X₂) q) := hfree (Fin m) a n q
        letI : IsIso (HomologicalComplex.homologyMap
            (coefficientTensorToCompletedCochain R I S.X₂) (q+1)) := hfree (Fin m) a n (q+1)
        letI : IsIso (HomologicalComplex.homologyMap
            (coefficientTensorToCompletedCochain R I T.X₂) q) := hfree (Fin l) b n q
        letI : IsIso (HomologicalComplex.homologyMap
            (coefficientTensorToCompletedCochain R I T.X₂) (q+1)) := hfree (Fin l) b n (q+1)
        letI : IsIso (HomologicalComplex.homologyMap
            (coefficientTensorToCompletedCochain R I T.X₁) (q+1)) := hD
        exact coefficientTensorCompletion_twoRow_iso R I S T hS hT hSc hTc rfl q
          (hfree (Fin m) a n q) inferInstance inferInstance inferInstance hA inferInstance

theorem orderedLaurentKernel_theta_isIso
    {ι κ : Type} [Fintype ι] [Fintype κ] (d : ι → ℤ) (e : κ → ℤ)
    (f : (ι → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
      (κ → MvPolynomial (Fin N) R))
    (hf : ∀ n x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d n →
      f x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e n)
    (n : ℤ) (q : ℕ) :
    IsIso (HomologicalComplex.homologyMap (coefficientTensorToCompletedCochain R I
      (orderedLaurentShiftedKernelCochainComplex R N d e f hf n)) q) :=
  orderedLaurentKernel_theta_isIso_bound R N I hfree (N-q) q le_rfl ι κ d e f hf n

end VasiuICM
#print axioms VasiuICM.orderedLaurentKernel_theta_isIso_bound
#print axioms VasiuICM.orderedLaurentKernel_theta_isIso
