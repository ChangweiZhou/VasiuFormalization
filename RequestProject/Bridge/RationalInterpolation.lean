import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Rational functions taking values in a subfield

Let `K → L` be a field extension and `N / D` a quotient of polynomials over `L` of degrees at
most `d`. If it takes values in `K` at `2d + 1` points of `K` where `D` does not vanish, then
`N / D = N' / D'` for polynomials `N'`, `D'` over `K` with `D' ≠ 0`.

The proof is linear algebra: the homogeneous system `N'(a) = b(a) D'(a)` in the `2d + 2`
coefficients of `N'` and `D'` has a nonzero solution over `K`, and `N' D - N D'` has degree at most
`2d` and vanishes at the `2d + 1` points.

This is step (i-b1) of CM-4e in the CM main theorem plan.
-/

open Polynomial Module

namespace VasiuICM.RationalInterpolation

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **Rational interpolation over a subfield.** -/
theorem exists_map_mul_eq_mul_map {d : ℕ} {N D : L[X]} (hN : N.natDegree ≤ d)
    (hD : D.natDegree ≤ d) (hD0 : D ≠ 0) (S : Finset K) (hS : S.card = 2 * d + 1)
    (b : K → K) (hb : ∀ a ∈ S, N.eval (algebraMap K L a) =
      algebraMap K L (b a) * D.eval (algebraMap K L a)) :
    ∃ N' D' : K[X], D' ≠ 0 ∧ N'.natDegree ≤ d ∧ D'.natDegree ≤ d ∧
      N'.map (algebraMap K L) * D = N * D'.map (algebraMap K L) := by
  classical
  -- the linear map `(N', D') ↦ (a ↦ N'(a) - b(a) D'(a))`
  let V := degreeLT K (d + 1) × degreeLT K (d + 1)
  let f : V →ₗ[K] (S → K) := LinearMap.pi fun a : S ↦
    (Polynomial.leval (a : K)).comp ((degreeLT K (d + 1)).subtype.comp (LinearMap.fst K _ _)) -
      b a • (Polynomial.leval (a : K)).comp ((degreeLT K (d + 1)).subtype.comp (LinearMap.snd K _ _))
  have e1 : finrank K (degreeLT K (d + 1)) = d + 1 := by
    rw [(degreeLTEquiv K (d + 1)).finrank_eq, finrank_fin_fun]
  have : FiniteDimensional K (degreeLT K (d + 1)) :=
    (degreeLTEquiv K (d + 1)).symm.finiteDimensional
  have hlt : finrank K (S → K) < finrank K V := by
    simp only [V, finrank_prod, e1, finrank_fintype_fun_eq_card, Fintype.card_coe, hS]
    omega
  obtain ⟨⟨p, q⟩, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hlt)
  have hpq : ∀ a ∈ S, (p : K[X]).eval a = b a * (q : K[X]).eval a := by
    intro a ha
    have h0 : f (p, q) = 0 := hv
    have := congrFun h0 ⟨a, ha⟩
    simp [f] at this
    exact sub_eq_zero.mp this
  have hdeg : ∀ r : degreeLT K (d + 1), (r : K[X]).natDegree ≤ d := by
    intro r
    by_cases hr : (r : K[X]) = 0
    · simp [hr]
    have := mem_degreeLT.mp r.2
    have h2 := (natDegree_lt_iff_degree_lt (n := d + 1) hr).mpr (by exact_mod_cast this)
    omega
  have hpd := hdeg p
  have hqd := hdeg q
  -- the key identity
  have key : (p : K[X]).map (algebraMap K L) * D = N * (q : K[X]).map (algebraMap K L) := by
    rw [← sub_eq_zero]
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
      (S.map ⟨algebraMap K L, (algebraMap K L).injective⟩) ?_ ?_
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      simp only [Function.Embedding.coeFn_mk, eval_sub, eval_mul]
      rw [hb a ha, eval_map, eval_map, eval₂_at_apply, eval₂_at_apply, hpq a ha, map_mul]
      ring
    · rw [Finset.card_map, hS]
      calc ((p : K[X]).map (algebraMap K L) * D - N * (q : K[X]).map (algebraMap K L)).natDegree
          ≤ max ((p : K[X]).map (algebraMap K L) * D).natDegree
              (N * (q : K[X]).map (algebraMap K L)).natDegree := natDegree_sub_le _ _
        _ ≤ 2 * d := by
            refine max_le ?_ ?_
            · refine (natDegree_mul_le).trans ?_
              rw [natDegree_map]; omega
            · refine (natDegree_mul_le).trans ?_
              rw [natDegree_map]; omega
        _ < 2 * d + 1 := by omega
  refine ⟨p, q, ?_, hpd, hqd, key⟩
  intro hq0
  apply hv0
  have hp0 : (p : K[X]) = 0 := by
    rw [hq0, Polynomial.map_zero, mul_zero, mul_eq_zero] at key
    rcases key with h | h
    · exact (Polynomial.map_eq_zero_iff (algebraMap K L).injective).mp h
    · exact absurd h hD0
  ext <;> simp [hp0, hq0]

end VasiuICM.RationalInterpolation
