import RequestProject.Vasiu.StandardModularFullLevelSaturation

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-!
# `𝔸_f^× = ℚ^× · Ẑ^×`: class number one for `ℚ`, in idele form

Informal source references.

* `Va3_src/Va3_2003.tex`, §3.2.7(3): the toric factor of the target Shimura
  datum contributes only the idele class set `ℚ^× \ 𝔸_f^× / H₂^{tor}`.
* `Vasiu_integral_models_streamlined.tex`, §8.1.

The class-set computation needs the factorization of a finite idele as a
rational number times an integral unit.  This module derives that factorization
from the already proved lattice saturation of `GL₂`:

`StandardModularFullLevelReduction.exists_rationalMatrix_mul_integral` states
`GL₂(𝔸_f) = GL₂(ℚ) · GL₂(Ẑ)`, i.e. that every finite-adelic lattice is
`GL₂(ℚ)`-equivalent to the standard integral one.  Applying it to the diagonal
matrix `diag(u,1)` and taking determinants yields

`𝔸_f^× = ℚ^× · Ẑ^×`  (`exists_rational_mul_integralUnit`),

which is class number one for `ℚ` in the form used below.  No new arithmetic
input is introduced: the content is the already-formalized elementary divisor
argument for rank-two lattices.
-/

noncomputable section

namespace VasiuICM
namespace StandardModularIdeleFactorization

open StandardModularFullLevelReduction

/-- The diagonal matrix `diag(u,1)` over a commutative ring, as an actual unit
of the matrix ring. -/
def diagUnit {R : Type} [CommRing R] (u : Rˣ) :
    Matrix.GeneralLinearGroup (Fin 2) R where
  val := Matrix.diagonal ![(u : R), 1]
  inv := Matrix.diagonal ![((u⁻¹ : Rˣ) : R), 1]
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    rw [show (fun i => ![(u : R), 1] i * ![((u⁻¹ : Rˣ) : R), 1] i) = fun _ => (1 : R) by
      funext i
      fin_cases i <;> simp]
    simpa using! (Matrix.diagonal_one (n := Fin 2) (α := R))
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    rw [show (fun i => ![((u⁻¹ : Rˣ) : R), 1] i * ![(u : R), 1] i) = fun _ => (1 : R) by
      funext i
      fin_cases i <;> simp]
    simpa using! (Matrix.diagonal_one (n := Fin 2) (α := R))

@[simp] theorem det_diagUnit {R : Type} [CommRing R] (u : Rˣ) :
    Matrix.det (diagUnit u : Matrix (Fin 2) (Fin 2) R) = (u : R) := by
  change Matrix.det (Matrix.diagonal ![(u : R), 1]) = (u : R)
  rw [Matrix.det_diagonal]
  simp

/-- Differences of integral finite adeles are integral. -/
theorem sub_mem_integralSet {x y : RationalFiniteAdeleRing}
    (hx : x ∈ rationalFiniteAdeleIntegralSet)
    (hy : y ∈ rationalFiniteAdeleIntegralSet) :
    x - y ∈ rationalFiniteAdeleIntegralSet := by
  rw [RationalFiniteAdeleIntegralSet.mem_iff] at hx hy ⊢
  intro v
  exact (v.adicCompletionIntegers ℚ).sub_mem (hx v) (hy v)

/-- The determinant of an integral finite-adelic matrix is an integral finite
adele. -/
theorem det_mem_integralSet_of_integral
    {k : GeneralLinearTwoFiniteAdeleMatrixGroup}
    (hk : generalLinearTwoMatrixIntegral k) :
    Matrix.det (k : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) ∈
      rationalFiniteAdeleIntegralSet := by
  rw [Matrix.det_fin_two]
  exact sub_mem_integralSet
    (RationalFiniteAdeleIntegralSet.mul_mem (hk.1 0 0) (hk.1 1 1))
    (RationalFiniteAdeleIntegralSet.mul_mem (hk.1 0 1) (hk.1 1 0))

/-- **`𝔸_f^× = ℚ^× · Ẑ^×`.**

Every finite idele is a nonzero rational number times a finite adele which is
integral together with its inverse. -/
theorem exists_rational_mul_integralUnit (u : RationalFiniteAdeleRingˣ) :
    ∃ (r : ℚˣ) (w : RationalFiniteAdeleRingˣ),
      (w : RationalFiniteAdeleRing) ∈ rationalFiniteAdeleIntegralSet ∧
        ((w⁻¹ : RationalFiniteAdeleRingˣ) : RationalFiniteAdeleRing) ∈
          rationalFiniteAdeleIntegralSet ∧
        (u : RationalFiniteAdeleRing) =
          algebraMap ℚ RationalFiniteAdeleRing (r : ℚ) * (w : RationalFiniteAdeleRing) := by
  obtain ⟨q, k, hk, hfactor⟩ := exists_rationalMatrix_mul_integral (diagUnit u)
  -- determinants of the two sides
  have hdet := congrArg
    (fun g : FiniteAdeleMatrixGL2 =>
      Matrix.det (g : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing)) hfactor
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, det_diagUnit] at hdet
  -- the rational determinant
  refine ⟨Matrix.GeneralLinearGroup.det q, ?_⟩
  refine ⟨⟨Matrix.det (k : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing),
    Matrix.det ((k⁻¹ : GeneralLinearTwoFiniteAdeleMatrixGroup) :
      Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing), ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [← Matrix.det_mul, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel]
    simpa using! (Matrix.det_one (n := Fin 2) (R := RationalFiniteAdeleRing))
  · rw [← Matrix.det_mul, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel]
    simpa using! (Matrix.det_one (n := Fin 2) (R := RationalFiniteAdeleRing))
  · exact det_mem_integralSet_of_integral hk
  · exact det_mem_integralSet_of_integral ⟨hk.2, by simpa using! hk.1⟩
  · have hq : Matrix.det ((rationalMatrixToFiniteAdeles q :
        FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) =
        algebraMap ℚ RationalFiniteAdeleRing
          (Matrix.det (q : Matrix (Fin 2) (Fin 2) ℚ)) := by
      change Matrix.det ((q : Matrix (Fin 2) (Fin 2) ℚ).map
        (algebraMap ℚ RationalFiniteAdeleRing)) = _
      exact (RingHom.map_det (algebraMap ℚ RationalFiniteAdeleRing)
        (q : Matrix (Fin 2) (Fin 2) ℚ)).symm
    rw [hq] at hdet
    exact hdet.symm

end StandardModularIdeleFactorization
end VasiuICM
