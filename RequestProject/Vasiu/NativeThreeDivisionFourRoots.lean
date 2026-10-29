import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.Fintype.Fin

/-! Four actual distinct roots give the exact native three-division
factorization. The root hypotheses are explicit until supplied by the
separate geometric marking construction. -/
noncomputable section
namespace VasiuICM
open Polynomial
variable {K : Type*} [Field K] (W : WeierstrassCurve K)
  (h3 : (3 : K) ≠ 0) (xs : Fin 4 → K) (hinj : Function.Injective xs)
  (hroot : ∀ i, W.Ψ₃.eval (xs i) = 0)

local instance : DecidableEq K := Classical.decEq K
include h3 xs hinj hroot

private theorem threeDivision_roots_eq_image :
    W.Ψ₃.roots = (Finset.univ.image xs).val := by
  classical
  apply roots_eq_of_natDegree_le_card_of_ne_zero
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hroot i
  · simp [W.natDegree_Ψ₃ h3, Finset.card_image_of_injective _ hinj]
  · exact W.Ψ₃_ne_zero h3

theorem nativeThreeDivision_factorization_of_four_roots :
    W.Ψ₃ = C (3 : K) * ∏ i : Fin 4, (X - C (xs i)) := by
  classical
  have hr := threeDivision_roots_eq_image W h3 xs hinj hroot
  have hc : W.Ψ₃.roots.card = W.Ψ₃.natDegree := by
    rw [hr, W.natDegree_Ψ₃ h3]
    change (Finset.univ.image xs).card = 4
    rw [Finset.card_image_of_injective _ hinj]
    simp only [Finset.card_univ, Fintype.card_fin]
  calc
    W.Ψ₃ = C (3 : K) * ∏ x ∈ Finset.univ.image xs, (X - C x) := by
      rw [← W.Ψ₃.C_leadingCoeff_mul_prod_multiset_X_sub_C hc,
        W.leadingCoeff_Ψ₃ h3, hr, Finset.prod_eq_multiset_prod]
    _ = C (3 : K) * ∏ i : Fin 4, (X - C (xs i)) := by
      rw [Finset.prod_image (fun i _ j _ h => hinj h)]

theorem nativeThreeDivision_splits_of_four_roots : W.Ψ₃.Splits := by
  classical
  apply splits_iff_card_roots.mpr
  rw [threeDivision_roots_eq_image W h3 xs hinj hroot]
  rw [W.natDegree_Ψ₃ h3]
  change (Finset.univ.image xs).card = 4
  rw [Finset.card_image_of_injective _ hinj]
  simp only [Finset.card_univ, Fintype.card_fin]

#print axioms nativeThreeDivision_factorization_of_four_roots
#print axioms nativeThreeDivision_splits_of_four_roots
end VasiuICM
