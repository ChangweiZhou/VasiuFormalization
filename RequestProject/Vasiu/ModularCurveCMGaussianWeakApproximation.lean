import RequestProject.Vasiu.ModularCurveCMGaussianArithmetic
import RequestProject.External.FLT.AdicWeakApproximation

/-!
# Weak approximation at all Gaussian primes above a rational prime

The index is Mathlib's actual finite set of prime ideals above v. Its
nonzero ideals define the completions of the actual CM field K.
Simultaneous approximation and density follow from the proved standalone
Dedekind weak-approximation theorem, using the already established Gaussian
integer fraction-field structure. No density or finiteness premise is supplied.

This removes the density prerequisite from the local product-comparison
argument. Surjectivity of the tensor comparison and its injectivity by
local dimensions remain to be proved.
-/

noncomputable section
open IsDedekindDomain
open scoped WithZero
namespace VasiuICM.CMGaussianWeakApproximation
open CMCocharacterDescent CMGaussianArithmetic

def primeAbove (v : HeightOneSpectrum ℤ)
    (w : v.asIdeal.primesOver GaussianInt) : HeightOneSpectrum GaussianInt where
  asIdeal := w.val
  isPrime := w.property.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver v.ne_bot w.property

theorem primeAbove_injective (v : HeightOneSpectrum ℤ) :
    Function.Injective (primeAbove v) := by
  intro w z h
  exact Subtype.ext (congrArg HeightOneSpectrum.asIdeal h)

theorem approximate_above (v : HeightOneSpectrum ℤ)
    (x : (w : v.asIdeal.primesOver GaussianInt) → (primeAbove v w).adicCompletion K)
    (gamma : v.asIdeal.primesOver GaussianInt → ℤᵐ⁰ˣ) :
    ∃ a : K, ∀ w,
      Valued.v (algebraMap K ((primeAbove v w).adicCompletion K) a - x w) < gamma w :=
  CMIntegralApproximation.approximate_completion_family K (primeAbove v)
    (primeAbove_injective v) x gamma

theorem diagonal_dense_above (v : HeightOneSpectrum ℤ) :
    DenseRange (algebraMap K
      ((w : v.asIdeal.primesOver GaussianInt) → (primeAbove v w).adicCompletion K)) :=
  CMIntegralApproximation.diagonal_dense K (primeAbove v) (primeAbove_injective v)

end VasiuICM.CMGaussianWeakApproximation

