import RequestProject.Vasiu.ModularCurveCMGaussianArithmetic
import RequestProject.External.FLT.AdicCompletionEmbedding
import Mathlib.Algebra.Algebra.Hom.Rat

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-!
# Local completion maps for the actual CM field

For every Gaussian prime, construct its contracted rational prime and the
continuous map between the corresponding completions of Q and the actual K.
The ramification exponent formula is proved on field elements and completed
elements; the map preserves and reflects membership in the integer rings.
The local tensor comparison has the exact diagonal K-element formula.

This is the local-map prerequisite for the finite-adele comparison in the
Vasiu section 2.7 reciprocity construction. Bijectivity of the comparison
with the product over primes, and the Artin theorem, are still separate.
-/

noncomputable section
open IsDedekindDomain
open scoped WithZero TensorProduct
namespace VasiuICM.CMGaussianCompletion
open CMCocharacterDescent CMGaussianArithmetic

def rationalPrime (w : HeightOneSpectrum GaussianInt) : HeightOneSpectrum ℤ where
  asIdeal := w.asIdeal.under ℤ
  isPrime := inferInstance
  ne_bot := Ideal.under_ne_bot ℤ w.ne_bot

def ramificationIndex (w : HeightOneSpectrum GaussianInt) : ℕ :=
  -- Mathlib Dec 2026: the classical ramification index is now `Ideal.ramificationIdx'`
  -- (the unprimed name is a new localisation-based index); same quantity as at the baseline.
  Ideal.ramificationIdx' (rationalPrime w).asIdeal w.asIdeal

theorem ramificationIndex_ne_zero (w : HeightOneSpectrum GaussianInt) :
    ramificationIndex w ≠ 0 :=
  CMValuationBaseChange.ramification_ne_zero (rationalPrime w) w rfl
    (algebraMap ℤ GaussianInt).injective_int

theorem valuation_rat (w : HeightOneSpectrum GaussianInt) (x : ℚ) :
    w.valuation K (algebraMap ℚ K x) =
      (rationalPrime w).valuation ℚ x ^ ramificationIndex w :=
  (CMValuationBaseChange.valuation_restrict (rationalPrime w) w rfl
    (algebraMap ℤ GaussianInt).injective_int ℚ K x).symm

def rationalCompletionEmbedding (w : HeightOneSpectrum GaussianInt) :
    (rationalPrime w).adicCompletion ℚ →ₐ[ℚ] w.adicCompletion K :=
  (CMValuationBaseChange.completionEmbedding (rationalPrime w) w rfl
    (algebraMap ℤ GaussianInt).injective_int ℚ K).toRatAlgHom

theorem rationalCompletionEmbedding_continuous (w : HeightOneSpectrum GaussianInt) :
    Continuous (rationalCompletionEmbedding w) :=
  CMValuationBaseChange.completionEmbedding_continuous (rationalPrime w) w rfl
    (algebraMap ℤ GaussianInt).injective_int ℚ K

theorem rationalCompletionEmbedding_valuation (w : HeightOneSpectrum GaussianInt)
    (x : (rationalPrime w).adicCompletion ℚ) :
    Valued.v (rationalCompletionEmbedding w x) = Valued.v x ^ ramificationIndex w :=
  CMValuationBaseChange.completionEmbedding_valuation (rationalPrime w) w rfl
    (algebraMap ℤ GaussianInt).injective_int ℚ K x

theorem rationalCompletionEmbedding_integral_iff (w : HeightOneSpectrum GaussianInt)
    (x : (rationalPrime w).adicCompletion ℚ) :
    rationalCompletionEmbedding w x ∈ w.adicCompletionIntegers K ↔
      x ∈ (rationalPrime w).adicCompletionIntegers ℚ :=
  CMValuationBaseChange.completionEmbedding_integral_iff (rationalPrime w) w rfl
    (algebraMap ℤ GaussianInt).injective_int ℚ K x

theorem rationalCompletionEmbedding_rat (w : HeightOneSpectrum GaussianInt) (x : ℚ) :
    rationalCompletionEmbedding w (algebraMap ℚ _ x) =
      algebraMap K (w.adicCompletion K) (algebraMap ℚ K x) := by
  rw [(rationalCompletionEmbedding w).commutes,
    IsScalarTower.algebraMap_apply ℚ K (w.adicCompletion K)]

/-- The actual local tensor comparison, before proving the product decomposition. -/
def localTensorMap (w : HeightOneSpectrum GaussianInt) :
    K ⊗[ℚ] (rationalPrime w).adicCompletion ℚ →ₐ[K] w.adicCompletion K :=
  Algebra.TensorProduct.lift (Algebra.ofId K _) (rationalCompletionEmbedding w)
    (fun _ _ => Commute.all _ _)

theorem localTensorMap_tmul (w : HeightOneSpectrum GaussianInt)
    (x : K) (y : (rationalPrime w).adicCompletion ℚ) :
    localTensorMap w (x ⊗ₜ[ℚ] y) =
      algebraMap K (w.adicCompletion K) x * rationalCompletionEmbedding w y := rfl

theorem localTensorMap_diagonal (w : HeightOneSpectrum GaussianInt) (x : K) :
    localTensorMap w (x ⊗ₜ[ℚ] 1) = algebraMap K (w.adicCompletion K) x := by
  rw [localTensorMap_tmul, map_one, mul_one]

end VasiuICM.CMGaussianCompletion

