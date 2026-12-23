import Mathlib

-- Mathlib v4.34: with the project-wide `respectTransparency := false`, instance search
-- here runs away; this file uses the Lean default.
set_option backward.isDefEq.respectTransparency true

-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000

/-!
# The Jacobian independence criterion

`CURRENT_FRONTIER.md` (revision 5.26) names, as the last missing step of Va3 6.2.3's field `N`
for the smooth test class, *the Jacobian criterion*: the `c` defining equations of a standard
smooth presentation are independent in the cotangent space of the local ring at any point of the
presented algebra.

This file proves the arithmetic core of that criterion, over a polynomial ring and at an
arbitrary prime `P` (not necessarily a rational point).  The mechanism is the classical
derivation argument: a relation

`s · f i₀ = a + ∑ j, c j · f j`   (`a ∈ P ^ 2`, `c i₀ = 0`, `s ∉ P`)

is differentiated by the partial derivatives `∂/∂xₗ`; because every `f j` lies in `P` and
`∂(P ^ 2) ⊆ P`, it collapses modulo `P` to a nontrivial vector in the kernel of the jacobian
matrix, contradicting the invertibility of its determinant.

## Contents (no `sorry`, no new axioms)

* `VasiuICM.Foundations.Derivation.mem_of_mem_sq` — a derivation maps `I ^ 2` into `I`.
* `VasiuICM.Foundations.jacobian_no_relation` — the derivation argument: with an invertible
  jacobian there is no such relation.
-/

set_option maxHeartbeats 1000000

universe u v

namespace VasiuICM.Foundations

open MvPolynomial

/-- A derivation maps the square of an ideal into the ideal: `D (x * y) = x • D y + y • D x`
lies in `I` whenever `x, y ∈ I`.  This is the step of the Jacobian criterion which says that
elements of `P ^ 2` do not contribute to the differentiated relation. -/
theorem Derivation.mem_of_mem_sq {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (I : Ideal A) {a : A} (ha : a ∈ I ^ 2) : D a ∈ I := by
  rw [pow_two] at ha
  refine Submodule.mul_induction_on ha ?_ ?_
  · intro m hm n hn
    have hmn : D (m * n) = m * D n + n * D m := by
      rw [D.leibniz m n]
      simp [smul_eq_mul]
    rw [hmn]
    exact I.add_mem (I.mul_mem_right _ hm) (I.mul_mem_right _ hn)
  · intro x y hx hy
    rw [map_add]
    exact I.add_mem hx hy

variable {k : Type u} [CommRing k] {ι : Type*} {σ : Type*} [Fintype σ] [DecidableEq σ]

-- Mathlib v4.31.0: the quotient-ring scalar instances need more search fuel here.
set_option synthInstance.maxHeartbeats 200000 in
/-- **The Jacobian independence criterion.**  Let `f : σ → k[xᵢ]` be relations contained in a
prime `P`, let `mp : σ → ι` select one variable per relation, and assume the jacobian
determinant `det (∂ f j / ∂ x_{mp l})` does not lie in `P` (which is the meaning of
"the jacobian is invertible" at the points lying over `P`).  Then no relation of the form
`s · f i₀ = a + ∑ j, c j · f j` with `a ∈ P ^ 2`, `c i₀ = 0` and `s ∉ P` can hold.

Equivalently: modulo `P ^ 2` and the other relations, `f i₀` is not a multiple of the remaining
relations — the independence in the cotangent space required by the Jacobian criterion of
`CURRENT_FRONTIER.md` (revision 5.26). -/
theorem jacobian_no_relation
    (P : Ideal (MvPolynomial ι k)) [hP : P.IsPrime]
    (f : σ → MvPolynomial ι k) (mp : σ → ι)
    (hf : ∀ j, f j ∈ P)
    (hdet : (Matrix.of fun l j => (pderiv (mp l)) (f j)).det ∉ P)
    (i₀ : σ) (s : MvPolynomial ι k) (hs : s ∉ P)
    (c : σ → MvPolynomial ι k) (hc : c i₀ = 0)
    (a : MvPolynomial ι k) (ha : a ∈ P ^ 2)
    (heq : s * f i₀ = a + ∑ j, c j * f j) : False := by
  classical
  set π : MvPolynomial ι k →+* MvPolynomial ι k ⧸ P := Ideal.Quotient.mk P with hπ
  haveI : IsDomain (MvPolynomial ι k ⧸ P) := Ideal.Quotient.isDomain P
  -- the jacobian matrix modulo `P`
  set N : Matrix σ σ (MvPolynomial ι k) := Matrix.of fun l j => (pderiv (mp l)) (f j) with hN
  set M : Matrix σ σ (MvPolynomial ι k ⧸ P) := N.map π with hM
  have hMdet : M.det = π N.det := by
    simpa [hM] using! (RingHom.map_det π N).symm
  have hMdet0 : M.det ≠ 0 := by
    rw [hMdet, hπ, Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact hdet
  -- the vector witnessing the relation
  set v : σ → MvPolynomial ι k ⧸ P := fun j => π ((if j = i₀ then s else 0) - c j) with hv
  have hker : ∀ x ∈ P, π x = 0 := fun x hx => (Ideal.Quotient.eq_zero_iff_mem).2 hx
  have hrow : ∀ l : σ, M.mulVec v l = 0 := by
    intro l
    have hd := congrArg (fun x : MvPolynomial ι k => (pderiv (mp l)) x) heq
    simp only [map_add, map_sum, Derivation.leibniz, smul_eq_mul] at hd
    -- push to the quotient
    have hq := congrArg π hd
    simp only [map_add, map_sum, map_mul] at hq
    have hfa : π ((pderiv (mp l)) a) = 0 :=
      hker _ (Derivation.mem_of_mem_sq (pderiv (mp l)) P ha)
    have hf0 : ∀ j, π (f j) = 0 := fun j => hker _ (hf j)
    rw [hfa, hf0 i₀] at hq
    simp only [hf0, zero_mul, add_zero, zero_add] at hq
    -- `hq : π s * π (∂ f i₀) = ∑ j, π (c j) * π (∂ f j)`
    simp only [Matrix.mulVec, dotProduct]
    have hexp : ∀ j : σ, M l j * v j =
        (if j = i₀ then π s * π ((pderiv (mp l)) (f j)) else 0)
          - π (c j) * π ((pderiv (mp l)) (f j)) := by
      intro j
      simp only [hM, hN, hv, Matrix.map_apply, Matrix.of_apply, map_sub]
      split_ifs with hj <;> simp only [map_zero, zero_sub, mul_sub] <;> ring
    rw [Finset.sum_congr rfl (fun j _ => hexp j), Finset.sum_sub_distrib,
      Finset.sum_ite_eq' Finset.univ i₀]
    simp only [Finset.mem_univ, if_true]
    rw [hq, sub_self]
  have hvzero : v = 0 := by
    have hmul : M.adjugate.mulVec (M.mulVec v) = 0 := by
      have : M.mulVec v = 0 := funext hrow
      rw [this]
      simp
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul] at hmul
    have : (M.det • (1 : Matrix σ σ (MvPolynomial ι k ⧸ P))).mulVec v = M.det • v := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [this] at hmul
    funext j
    have hj : M.det * v j = 0 := congrFun hmul j
    rcases mul_eq_zero.1 hj with h | h
    · exact absurd h hMdet0
    · simpa using! h
  have : π s = 0 := by
    have := congrFun hvzero i₀
    simpa [hv, hc] using! this
  exact hs ((Ideal.Quotient.eq_zero_iff_mem).1 this)

end VasiuICM.Foundations

/-! ## Soundness check -/

#print axioms VasiuICM.Foundations.Derivation.mem_of_mem_sq
#print axioms VasiuICM.Foundations.jacobian_no_relation
