import RequestProject.Vasiu.ModularCurveCMRestrictionOfScalars
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.NumberTheory.NumberField.Basic

/-!
# The Gaussian integer model of the actual CM field

The finite-idelic comparison needed in Vasiu section 2.7 requires an
arithmetic model of the same field used by the descended cocharacter.
We embed Mathlib's GaussianInt into CMCocharacterDescent.K by sending its
generator to the existing imaginary element.

Clearing the two rational-coordinate denominators proves that K is the
fraction field of this embedding. The integral basis and Mathlib's
Euclidean-domain theorem then identify GaussianInt with the full ring of
integers of K, compatibly with the embeddings into K. No fraction-field,
integral-closure, or number-field hypothesis is supplied by a caller.

These are arithmetic prerequisites. The local-completion and finite-adele
comparison, and the Artin and CM Galois-action theorems, are not proved here.
-/

namespace VasiuICM.CMGaussianArithmetic
open CMCocharacterDescent CMRestrictionOfScalars
noncomputable section

/-- The chosen Gaussian generator maps to the actual descended CM generator. -/
def gaussianEmbedding : GaussianInt →+* K :=
  Zsqrtd.lift ⟨imaginary, by simpa using! imaginary_sq⟩

theorem gaussianEmbedding_mk (a b : ℤ) :
    gaussianEmbedding ⟨a,b⟩ = (a : K) + (b : K) * imaginary := rfl

theorem gaussianEmbedding_injective : Function.Injective gaussianEmbedding := by
  apply Zsqrtd.lift_injective
  intro n h
  have := mul_self_nonneg n
  linarith

instance : Algebra GaussianInt K := gaussianEmbedding.toAlgebra
instance : FaithfulSMul GaussianInt K :=
  (faithfulSMul_iff_algebraMap_injective GaussianInt K).mpr gaussianEmbedding_injective

theorem field_coordinates (z : K) :
    z = ((quadraticFieldEquiv.symm z).re : K) +
      ((quadraticFieldEquiv.symm z).im : K) * imaginary := by
  obtain ⟨q, rfl⟩ := quadraticFieldEquiv.surjective z
  rw [AlgEquiv.symm_apply_apply]
  change toCMField q = _
  simp [toCMField, QuadraticAlgebra.lift, Algebra.smul_def]

/-- A common denominator for the two rational coordinates gives a Gaussian fraction. -/
theorem exists_gaussian_fraction (z : K) :
    ∃ a b : GaussianInt, b ≠ 0 ∧ z = gaussianEmbedding a / gaussianEmbedding b := by
  -- Use the product of the coordinate denominators, retaining a nonzero denominator.
  let r := (quadraticFieldEquiv.symm z).re
  let s := (quadraticFieldEquiv.symm z).im
  refine ⟨⟨r.num * s.den, s.num * r.den⟩, ⟨(r.den : ℤ) * s.den, 0⟩, ?_, ?_⟩
  · intro h
    have he := congrArg Zsqrtd.re h
    change (r.den : ℤ) * s.den = 0 at he
    exact (mul_ne_zero (by exact_mod_cast r.den_nz) (by exact_mod_cast s.den_nz)) he
  · rw [field_coordinates z]
    change (r : K) + (s : K) * imaginary = _
    rw [gaussianEmbedding_mk, gaussianEmbedding_mk]
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_zero, zero_mul, add_zero,
      Rat.cast_def]
    have hr : (r.den : K) ≠ 0 := by exact_mod_cast r.den_nz
    have hs : (s.den : K) ≠ 0 := by exact_mod_cast s.den_nz
    field_simp

instance : IsFractionRing GaussianInt K :=
  IsFractionRing.of_field GaussianInt K (fun z => by
    obtain ⟨a,b,_,h⟩ := exists_gaussian_fraction z
    exact ⟨a,b,h⟩)

def gaussianQuadraticEquiv : GaussianInt ≃ₐ[ℤ] QuadraticAlgebra ℤ (-1) 0 where
  toFun z := ⟨z.re,z.im⟩
  invFun z := ⟨z.re,z.im⟩
  left_inv z := rfl
  right_inv z := rfl
  map_mul' z w := by
    ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
  map_add' z w := rfl
  map_smul' n z := by
    ext <;> simp [zsmul_eq_mul, Zsqrtd.re_mul, Zsqrtd.im_mul]

def gaussianIntegralBasis : Module.Basis (Fin 2) ℤ GaussianInt :=
  (QuadraticAlgebra.basis (-1 : ℤ) 0).map gaussianQuadraticEquiv.symm.toLinearEquiv

instance : Module.Finite ℤ GaussianInt := Module.Finite.of_basis gaussianIntegralBasis
instance : FiniteDimensional ℚ K := Module.Finite.of_basis cmFieldBasis
instance : NumberField K := {}

instance : IsIntegralClosure GaussianInt ℤ K :=
  IsIntegralClosure.of_isIntegrallyClosedIn

/-- The Gaussian image is the entire integral closure of Z in the actual field. -/
theorem isIntegral_iff_gaussian (z : K) :
    IsIntegral ℤ z ↔ ∃ a : GaussianInt, gaussianEmbedding a = z :=
  IsIntegralClosure.isIntegral_iff

/-- Identification with Mathlib's actual ring of integers, not a chosen order. -/
def gaussianIntegersEquiv : GaussianInt ≃ₐ[ℤ] NumberField.RingOfIntegers K :=
  IsIntegralClosure.equiv ℤ GaussianInt K (NumberField.RingOfIntegers K)

theorem gaussianIntegersEquiv_embedding (a : GaussianInt) :
    algebraMap (NumberField.RingOfIntegers K) K (gaussianIntegersEquiv a) =
      gaussianEmbedding a :=
  IsIntegralClosure.algebraMap_equiv ℤ GaussianInt K (NumberField.RingOfIntegers K) a


end
end VasiuICM.CMGaussianArithmetic
