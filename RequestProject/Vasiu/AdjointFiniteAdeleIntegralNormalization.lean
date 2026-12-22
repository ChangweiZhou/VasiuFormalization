import RequestProject.Vasiu.AdjointMaximalEntryNormalization
import RequestProject.Vasiu.FiniteAdeleSelectedEntryUnit
import RequestProject.Vasiu.StandardModularGL2FiniteAdeleLevel

/-! The selected maximal local entries form an actual finite-adelic unit.
Its inverse scalar normalizes an actual adelic matrix; original adjoint
integrality then gives integrality of the matrix and its inverse at ALL places.
This is not yet the principal-congruence correction. -/
noncomputable section
-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
open scoped WithZero
open IsDedekindDomain
namespace VasiuICM.GL2Adjoint

abbrev FinitePlaces := HeightOneSpectrum ℤ
abbrev AdelicGL2 := Matrix.GeneralLinearGroup (Fin 2) RationalFiniteAdeleRing

def adeleEvaluation (v : FinitePlaces) : RationalFiniteAdeleRing →+* v.adicCompletion ℚ :=
  RestrictedProduct.evalRingHom (fun w : FinitePlaces => w.adicCompletion ℚ) v

def localMatrix (g : AdelicGL2) (v : FinitePlaces) :
    Matrix.GeneralLinearGroup (Fin 2) (v.adicCompletion ℚ) :=
  Matrix.GeneralLinearGroup.map (adeleEvaluation v) g

@[simp] theorem localMatrix_entry (g : AdelicGL2) (v : FinitePlaces) (i j : Fin 2) :
    localMatrix g v i j = g i j v := rfl

theorem exists_maximal_index (g : AdelicGL2) (v : FinitePlaces) :
    ∃ ij : Fin 2 × Fin 2, g ij.1 ij.2 v ≠ 0 ∧
      ∀ a b : Fin 2, (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰) (g a b v) ≤
        Valued.v (g ij.1 ij.2 v) := by
  obtain ⟨i,j,hn,hm⟩ := exists_maximal_entry
    (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰) (localMatrix g v)
  exact ⟨(i,j),hn,hm⟩

def maximalIndex (g : AdelicGL2) (v : FinitePlaces) : Fin 2 × Fin 2 :=
  (exists_maximal_index g v).choose

theorem maximalIndex_spec (g : AdelicGL2) (v : FinitePlaces) :
    g (maximalIndex g v).1 (maximalIndex g v).2 v ≠ 0 ∧
      ∀ a b : Fin 2, (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰) (g a b v) ≤
        Valued.v (g (maximalIndex g v).1 (maximalIndex g v).2 v) :=
  (exists_maximal_index g v).choose_spec

theorem selectedEntry_nonzero (g : AdelicGL2) (v : FinitePlaces) :
    FiniteAdeleSelectedEntryUnit.selected g (maximalIndex g) v ≠ 0 :=
  (maximalIndex_spec g v).1

theorem selectedEntry_ratios_integral (g : AdelicGL2) (v : FinitePlaces) (i j : Fin 2) :
    g i j v / FiniteAdeleSelectedEntryUnit.selected g (maximalIndex g) v ∈
      v.adicCompletionIntegers ℚ := by
  rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers]
  exact maximal_entry_ratios_integral
    (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰) (localMatrix g v)
    (maximalIndex g v).1 (maximalIndex g v).2
    (maximalIndex_spec g v).1 (maximalIndex_spec g v).2 i j

def maximalEntryUnit (g : AdelicGL2) : RationalFiniteAdeleRingˣ :=
  FiniteAdeleSelectedEntryUnit.selectedUnit g (maximalIndex g)
    (selectedEntry_nonzero g) (selectedEntry_ratios_integral g)

def integralNormalization (g : AdelicGL2) : AdelicGL2 :=
  Matrix.GeneralLinearGroup.scalar (Fin 2) (maximalEntryUnit g)⁻¹ * g

theorem adelic_scalar_mul_entry (u : RationalFiniteAdeleRingˣ) (g : AdelicGL2)
    (i j : Fin 2) :
    (Matrix.GeneralLinearGroup.scalar (Fin 2) u * g) i j = (u : RationalFiniteAdeleRing) * g i j := by
  change (Matrix.diagonal (fun _ : Fin 2 => (u : RationalFiniteAdeleRing)) *
    (g : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing)) i j = _
  rw [← Matrix.smul_eq_diagonal_mul]
  rfl

theorem integralNormalization_entry (g : AdelicGL2) (v : FinitePlaces) (i j : Fin 2) :
    integralNormalization g i j v =
      g i j v / FiniteAdeleSelectedEntryUnit.selected g (maximalIndex g) v := by
  rw [integralNormalization, adelic_scalar_mul_entry]
  change (FiniteAdeleSelectedEntryUnit.selected g (maximalIndex g) v)⁻¹ * g i j v = _
  rw [div_eq_mul_inv, mul_comm]

theorem integralNormalization_adjoint (g : AdelicGL2) :
    representation RationalFiniteAdeleRing (integralNormalization g) =
      representation RationalFiniteAdeleRing g := by
  rw [integralNormalization, map_mul, representation_scalar, one_mul]

/-- The hypotheses are precisely integrality of the actual original adjoint
matrix entries; the local normalized hypotheses are all proved, not supplied. -/
theorem integralNormalization_integral (g : AdelicGL2)
    (hAd : ∀ i j : Fin 3,
      (representation RationalFiniteAdeleRing g) i j ∈ rationalFiniteAdeleIntegralSet) :
    generalLinearTwoMatrixIntegral (integralNormalization g) := by
  have hg : ∀ (v : FinitePlaces) (i j : Fin 2),
      (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰)
        (localMatrix (integralNormalization g) v i j) ≤ 1 := by
    intro v i j
    rw [localMatrix_entry, integralNormalization_entry]
    exact (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers ℤ ℚ v).mp (selectedEntry_ratios_integral g v i j)
  have ha : ∀ (v : FinitePlaces) (i j : Fin 3),
      (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰)
        ((representation (v.adicCompletion ℚ) (localMatrix (integralNormalization g) v)) i j) ≤ 1 := by
    intro v i j
    have he := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 3) (v.adicCompletion ℚ) => M i j)
      (representation_map (adeleEvaluation v) (integralNormalization g))
    rw [integralNormalization_adjoint] at he
    change (representation (v.adicCompletion ℚ) (localMatrix (integralNormalization g) v)) i j =
      (representation RationalFiniteAdeleRing g) i j v at he
    rw [he]
    exact (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers ℤ ℚ v).mp
      ((RationalFiniteAdeleIntegralSet.mem_iff _).mp (hAd i j) v)
  have hd : ∀ v : FinitePlaces,
      (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰)
        (Matrix.det (localMatrix (integralNormalization g) v :
          Matrix (Fin 2) (Fin 2) (v.adicCompletion ℚ))) = 1 := by
    intro v
    apply normalized_det_valuation_eq_one _ _ (hg v) (ha v)
      (maximalIndex g v).1 (maximalIndex g v).2
    rw [localMatrix_entry, integralNormalization_entry]
    change Valued.v (g (maximalIndex g v).1 (maximalIndex g v).2 v /
      g (maximalIndex g v).1 (maximalIndex g v).2 v) = 1
    rw [div_self (maximalIndex_spec g v).1, map_one]
  constructor
  · intro i j
    rw [RationalFiniteAdeleIntegralSet.mem_iff]
    intro v
    exact (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers ℤ ℚ v).mpr (hg v i j)
  · intro i j
    rw [RationalFiniteAdeleIntegralSet.mem_iff]
    intro v
    apply (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers ℤ ℚ v).mpr
    have hi := inverse_entries_integral_of_det_valuation_one
      (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰)
      (localMatrix (integralNormalization g) v) (hg v) (hd v) i j
    simpa only [localMatrix, ← map_inv, Matrix.GeneralLinearGroup.map_apply] using! hi

#print axioms maximalEntryUnit
#print axioms integralNormalization_adjoint
#print axioms integralNormalization_integral
end VasiuICM.GL2Adjoint
