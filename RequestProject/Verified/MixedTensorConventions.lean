import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# Mixed tensor conventions

This file formalizes the concrete linear-algebra conventions at the beginning of
Section 3.1 ("Tensor conventions") of `Vasiu_integral_models_streamlined.tex`.
It constructs the `(a,b)` mixed tensor summands, their direct sum, homogeneous
inclusions, and the maximal degree of a finite indexed tensor family.
-/

universe uK uM uI

namespace VasiuICM

variable (K : Type uK) (M : Type uM)
variable [CommRing K] [AddCommGroup M] [Module K M]

/-- **Mixed tensor summand — Section 3.1, Tensor conventions.**

This is the source's summand
`M^{⊗ a} ⊗ (M*)^{⊗ b}`.  Its tensor degree is `a + b`. -/
abbrev MixedTensorComponent (a b : ℕ) : Type (max uK uM) :=
  TensorProduct K (TensorPower K a M) (TensorPower K b (Module.Dual K M))

/-- **Mixed tensor algebra — Section 3.1, Tensor conventions.**

This is the source's graded module
`M^⊗ = ⨁_{a,b ≥ 0} M^{⊗ a} ⊗ (M*)^{⊗ b}`. -/
abbrev MixedTensorAlgebra : Type (max uK uM) :=
  DirectSum (ℕ × ℕ) (fun ab => MixedTensorComponent K M ab.1 ab.2)

/-- **Homogeneous inclusion — Section 3.1, Tensor conventions.**

This inserts an `(a,b)` mixed tensor into the corresponding summand of the
source's direct sum `M^⊗`. -/
noncomputable def mixedTensorInclude (a b : ℕ) :
    MixedTensorComponent K M a b →ₗ[K] MixedTensorAlgebra K M :=
  DirectSum.lof K (ℕ × ℕ)
    (fun ab => MixedTensorComponent K M ab.1 ab.2) (a, b)

/-- **Degree of a homogeneous mixed tensor — Section 3.1, Tensor conventions.**

The source defines the degree of an element in the `(a,b)` summand to be
`a + b`. -/
def mixedTensorDegree (a b : ℕ) : ℕ := a + b

/-- **Finite mixed tensor family — Definition `def:admissible-tensors`, §3.1.**

This packages the concrete finite family `(s_α) ⊂ M^⊗` used by the source:
each index has a bidegree `(a,b)` and a tensor in that homogeneous summand.
Finiteness is represented by the `Fintype` instance on the index type. -/
structure MixedTensorFamily (ι : Type uI) [Fintype ι] where
  contravariantDegree : ι → ℕ
  covariantDegree : ι → ℕ
  tensor : (i : ι) → MixedTensorComponent K M
    (contravariantDegree i) (covariantDegree i)

namespace MixedTensorFamily

variable {K : Type uK} {M : Type uM} {ι : Type uI}
variable [CommRing K] [AddCommGroup M] [Module K M] [Fintype ι]

/-- **Degree of a member of a finite tensor family — Definition
`def:admissible-tensors`, §3.1.**  This is `a+b` for the member lying in the
source's `(a,b)` summand. -/
def memberDegree (T : MixedTensorFamily K M ι) (i : ι) : ℕ :=
  T.contravariantDegree i + T.covariantDegree i

/-- **Degree of a finite tensor family — Definition
`def:admissible-tensors`, §3.1.**  This is the maximum of the degrees of all
members, with the empty family's degree defined to be zero. -/
def degree (T : MixedTensorFamily K M ι) : ℕ :=
  Finset.univ.sup T.memberDegree

/-- Every tensor in the finite family has degree at most the family's maximal
degree, as required by the degree bound in Definition
`def:admissible-tensors`, §3.1. -/
theorem memberDegree_le_degree (T : MixedTensorFamily K M ι) (i : ι) :
    T.memberDegree i ≤ T.degree := by
  exact Finset.le_sup (f := T.memberDegree) (Finset.mem_univ i)

/-- **Pointwise form of the Faltings degree bound — Definition
`def:admissible-tensors`, §3.1.**  If the family has degree at most `N`, every
individual mixed tensor has degree at most `N`. -/
theorem memberDegree_le_of_degree_le (T : MixedTensorFamily K M ι) {N : ℕ}
    (hT : T.degree ≤ N) (i : ι) : T.memberDegree i ≤ N := by
  exact le_trans (Finset.le_sup (Finset.mem_univ i)) hT

/-- **Equivalent pointwise form of the family degree bound — Definition
`def:admissible-tensors`, §3.1.**  A finite family has degree at most `N`
exactly when each of its tensors does. -/
theorem degree_le_iff (T : MixedTensorFamily K M ι) (N : ℕ) :
    T.degree ≤ N ↔ ∀ i, T.memberDegree i ≤ N := by
  simp [degree, Finset.sup_le_iff]

/-- **Homogeneous realization of a finite tensor family — Section 3.1,
Tensor conventions.**  This regards each source tensor as an element of the
full direct sum `M^⊗`. -/
noncomputable def asMixedTensorAlgebra (T : MixedTensorFamily K M ι) (i : ι) :
    MixedTensorAlgebra K M :=
  mixedTensorInclude K M (T.contravariantDegree i) (T.covariantDegree i)
    (T.tensor i)

/-- **Union of two finite tensor families — Corollary (Admissible tensors for
Hodge data), §3.3.**  This is the source's union of the three derived-group
tensors with the finite toric tensor family, represented by a disjoint sum of
indices. -/
def sum {κ : Type*} [Fintype κ]
    (T : MixedTensorFamily K M ι) (U : MixedTensorFamily K M κ) :
    MixedTensorFamily K M (ι ⊕ κ) where
  contravariantDegree := Sum.elim T.contravariantDegree U.contravariantDegree
  covariantDegree := Sum.elim T.covariantDegree U.covariantDegree
  tensor
    | Sum.inl i => T.tensor i
    | Sum.inr j => U.tensor j

/-- The degree of a derived-group tensor is unchanged when it is included in
the union used by the admissibility Corollary of §3.3. -/
@[simp] theorem memberDegree_sum_inl {κ : Type*} [Fintype κ]
    (T : MixedTensorFamily K M ι) (U : MixedTensorFamily K M κ) (i : ι) :
    (T.sum U).memberDegree (Sum.inl i) = T.memberDegree i := by
  rfl

/-- The degree of a toric tensor is unchanged when it is included in the union
used by the admissibility Corollary of §3.3. -/
@[simp] theorem memberDegree_sum_inr {κ : Type*} [Fintype κ]
    (T : MixedTensorFamily K M ι) (U : MixedTensorFamily K M κ) (j : κ) :
    (T.sum U).memberDegree (Sum.inr j) = U.memberDegree j := by
  rfl

/-- **Degree of the united tensor family — Corollary (Admissible tensors for
Hodge data), §3.3.**  The degree of the source's union of the derived and toric
families is the maximum of their degrees. -/
theorem degree_sum {κ : Type*} [Fintype κ]
    (T : MixedTensorFamily K M ι) (U : MixedTensorFamily K M κ) :
    (T.sum U).degree = max T.degree U.degree := by
  simp only [degree]
  apply le_antisymm
  · apply Finset.sup_le
    intro x _
    cases x with
    | inl i => exact le_trans (Finset.le_sup (f := T.memberDegree) (Finset.mem_univ i)) (le_max_left _ _)
    | inr j => exact le_trans (Finset.le_sup (f := U.memberDegree) (Finset.mem_univ j)) (le_max_right _ _)
  · apply max_le
    · apply Finset.sup_le_iff.mpr
      intro i _
      exact le_trans (by simp) (Finset.le_sup (f := (T.sum U).memberDegree) (Finset.mem_univ (Sum.inl i)))
    · apply Finset.sup_le_iff.mpr
      intro j _
      exact le_trans (by simp) (Finset.le_sup (f := (T.sum U).memberDegree) (Finset.mem_univ (Sum.inr j)))

end MixedTensorFamily
end VasiuICM
