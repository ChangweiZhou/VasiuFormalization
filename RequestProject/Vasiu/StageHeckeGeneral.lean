import RequestProject.Vasiu.StageHeckePLocal
import RequestProject.Vasiu.StandardModularGL2PrincipalLevel
import RequestProject.Vasiu.FullPositiveNormalizationLift

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

/-!
# Matrices conjugating principal levels are `p`-integral up to a power of `p`

If `G = q k` (`q` rational, `k` integral) conjugates the principal level `K(N)` into `K(N')`
with `N` prime to `p`, then the rational factor `q` conjugates the off-diagonal elementary
matrices into `p`-integral matrices, so `q = p ^ a q'` with `q'` and `q'⁻¹` `p`-integral.
-/
noncomputable section
open IsDedekindDomain
namespace VasiuICM.RationalPIntegral
open StandardModularFullLevelReduction

variable (p : ℕ) [hpf : Fact p.Prime]

/-- The integer unipotent matrices. -/
def unipotent (c : ℤ) (upper : Bool) : IntegralMatrixGL2 :=
  if upper then
    ⟨!![1, c; 0, 1], !![1, -c; 0, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp,
      by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  else
    ⟨!![1, 0; c, 1], !![1, 0; -c, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp,
      by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

theorem unipotent_mem_principal (N : ℕ) (upper : Bool) :
    rationalMatrixToFiniteAdeles (integralMatrixToRationals (unipotent N upper)) ∈
      generalLinearTwoMatrixPrincipalLevel N := by
  refine ⟨(rationalMatrix_mem_integral_iff_exists_integral _).mpr ⟨_, rfl⟩, ?_⟩
  intro i j
  cases upper <;> fin_cases i <;> fin_cases j <;>
    simp [unipotent, rationalMatrixToFiniteAdeles, integralMatrixToRationals,
      Matrix.GeneralLinearGroup.map, FiniteAdeleIntegralMultiple.zero] <;>
    exact ⟨1, RationalFiniteAdeleIntegralSet.one_mem, by simp⟩

theorem unipotent_matrix (c : ℤ) (upper : Bool) :
    ((integralMatrixToRationals (unipotent c upper) : RationalMatrixGL2) : Matrix (Fin 2) (Fin 2) ℚ) =
      1 + (c : ℚ) • elem (if upper then 0 else 1) (if upper then 1 else 0) := by
  ext i j
  cases upper <;> fin_cases i <;> fin_cases j <;>
    simp [unipotent, integralMatrixToRationals, Matrix.GeneralLinearGroup.map, elem]

theorem rational_conj_pInt (N N' : ℕ) (hNp : ¬ p ∣ N) (G : FiniteAdeleMatrixGL2)
    (hG : ∀ k ∈ generalLinearTwoMatrixPrincipalLevel N,
      G⁻¹ * k * G ∈ generalLinearTwoMatrixPrincipalLevel N')
    (q : RationalMatrixGL2) (k0 : generalLinearTwoMatrixIntegralSubgroup)
    (hf : rationalMatrixToFiniteAdeles q * k0.val = G) (upper : Bool) (k l : Fin 2) :
    PInt p ((((q⁻¹ : RationalMatrixGL2) : Matrix (Fin 2) (Fin 2) ℚ) *
      elem (if upper then 0 else 1) (if upper then 1 else 0) * (q : Matrix (Fin 2) (Fin 2) ℚ)) k l) := by
  let u := integralMatrixToRationals (unipotent N upper)
  let U := rationalMatrixToFiniteAdeles u
  have h1 := (hG U (unipotent_mem_principal N upper)).1
  have hI : finiteMatrixIntegralAt (pPlace p) (G⁻¹ * U * G) :=
    finiteMatrixIntegralAt_of_integral (pPlace p) ⟨_, h1⟩
  have hk := finiteMatrixIntegralAt_of_integral (pPlace p) k0
  have hki := finiteMatrixIntegralAt_of_integral (pPlace p) k0⁻¹
  have h2 := finiteMatrixIntegralAt_mul (pPlace p) (finiteMatrixIntegralAt_mul (pPlace p) hk hI) hki
  have e : k0.val * (G⁻¹ * U * G) * (k0⁻¹).val = rationalMatrixToFiniteAdeles (q⁻¹ * u * q) := by
    rw [← hf, map_mul, map_mul, map_inv]
    simp only [Subgroup.coe_inv]
    group
    rfl
  rw [e] at h2
  have h3 : PInt p (((q⁻¹ * u * q : RationalMatrixGL2) : Matrix (Fin 2) (Fin 2) ℚ) k l) :=
    (algebraMap_mem_integers_iff p _).mp (h2.1 k l)
  have hm : ((q⁻¹ * u * q : RationalMatrixGL2) : Matrix (Fin 2) (Fin 2) ℚ) =
      1 + (N : ℚ) • (((q⁻¹ : RationalMatrixGL2) : Matrix (Fin 2) (Fin 2) ℚ) *
        elem (if upper then 0 else 1) (if upper then 1 else 0) * (q : Matrix (Fin 2) (Fin 2) ℚ)) := by
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul]
    change _ * ((integralMatrixToRationals (unipotent (N : ℤ) upper) : RationalMatrixGL2) :
      Matrix (Fin 2) (Fin 2) ℚ) * _ = _
    rw [unipotent_matrix, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one,
      Matrix.mul_smul, Matrix.smul_mul]
    push_cast; rfl
  rw [hm] at h3
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h3
  have h4 := pInt_sub p h3 (pInt_intCast p (if k = l then 1 else 0))
  have h5 : ((1 : Matrix (Fin 2) (Fin 2) ℚ) k l) + (N : ℚ) * (((q⁻¹ : RationalMatrixGL2) :
      Matrix (Fin 2) (Fin 2) ℚ) * elem (if upper then 0 else 1) (if upper then 1 else 0) *
      (q : Matrix (Fin 2) (Fin 2) ℚ)) k l - ((if k = l then 1 else 0 : ℤ) : ℚ) =
      ((N : ℤ) : ℚ) * (((q⁻¹ : RationalMatrixGL2) : Matrix (Fin 2) (Fin 2) ℚ) *
      elem (if upper then 0 else 1) (if upper then 1 else 0) * (q : Matrix (Fin 2) (Fin 2) ℚ)) k l := by
    rw [Matrix.one_apply]; split_ifs <;> push_cast <;> ring
  rw [h5] at h4
  refine pInt_of_mul_unit p ?_ h4
  intro hd; exact hNp (Int.natCast_dvd_natCast.mp hd)

end VasiuICM.RationalPIntegral
#print axioms VasiuICM.RationalPIntegral.rational_conj_pInt
