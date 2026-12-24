import RequestProject.Vasiu.FiniteHomogeneousSyzygyStep
import RequestProject.Vasiu.PolynomialIntegralGrading
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Exact.Basic

/-! One produced consecutive finite polynomial matrix. Its range is the
actual kernel of the given matrix; the kernel is never assumed free. -/
noncomputable section
universe u v w
namespace VasiuICM
variable (R : Type u) [CommRing R] [IsNoetherianRing R] (N : ℕ)
variable {ι : Type v} [Fintype ι] {κ : Type w} [Fintype κ]

theorem polynomialHomogeneousMatrix_exists_syzygy
    (d : ι → ℤ) (e : κ → ℤ)
    (f : (ι → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
      (κ → MvPolynomial (Fin N) R))
    (hf : ∀ n x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d n →
      f x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e n) :
    ∃ (s : Finset (ι → MvPolynomial (Fin N) R)) (a : s → ℤ),
      (∀ j : s, (j : ι → MvPolynomial (Fin N) R) ∈
        shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d (a j)) ∧
      LinearMap.range (homogeneousFinsetMap (A := MvPolynomial (Fin N) R) s) = f.ker ∧
      Function.Exact (homogeneousFinsetMap (A := MvPolynomial (Fin N) R) s) f ∧
      (∀ n x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) a n →
        homogeneousFinsetMap s x ∈
          shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d n) ∧
      (homogeneousFinsetMap (A := MvPolynomial (Fin N) R) s).ker.IsHomogeneous
        (shiftedFreePiece (polynomialIntegralPiece (Fin N) R) a) ∧
      (homogeneousFinsetMap (A := MvPolynomial (Fin N) R) s).ker.FG := by
  classical
  have hcomp : ∀ n x,
      f (DirectSum.decompose (shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d) x n :
        ι → MvPolynomial (Fin N) R) =
      (DirectSum.decompose (shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e)
        (f x) n : κ → MvPolynomial (Fin N) R) :=
    homogeneousMap_decompose
      (shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d)
      (shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e)
      f.toAddMonoidHom hf
  have hker := linearMap_kernel_isHomogeneous_of_components
    (shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d)
    (shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e) f hcomp
  obtain ⟨s,a,ha,hr,hk,hfg,hc⟩ := homogeneousSubmodule_exists_finite_shifted_step
    (polynomialIntegralPiece (Fin N) R)
    (shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d)
    f.ker hker (IsNoetherian.noetherian f.ker)
  refine ⟨s,a,ha,hr,LinearMap.exact_iff.mpr hr.symm,?_,hk,hfg⟩
  exact shiftedFreeGeneratingMap_homogeneous (polynomialIntegralPiece (Fin N) R)
    (shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d)
    a (fun j : s => (j : ι → MvPolynomial (Fin N) R)) ha

end VasiuICM
#print axioms VasiuICM.polynomialHomogeneousMatrix_exists_syzygy
