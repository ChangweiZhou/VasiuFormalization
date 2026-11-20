import RequestProject.Reuse.TruncatedPolynomialNilEvaluationDegreeCoherence

/-!
Status: accepted M1910–M1916 source; see
verification/publication-20261107-M1916/STATUS_ERRATUM.json. The original
drafting-status header was replaced comment-only after publication; the
recorded accepted_sha256 refers to the pre-edit bytes at commit de0c8c21.

Actual evaluation into an actually square-zero nonunital target factors
through the literal composite of the native quotient-ideal steps to J_1.
Here J_n is the image of the variable ideal in S / m^(n+1). Stage j is J_(j+1),
so the first-order projection at stage zero is the identity on J_1, not J_0.

All source and target multiplications remain the native multiplications.
There is no finite-variable hypothesis, substituted square-zero multiplication,
postulated evaluation identity, monomial expansion, coordinate bijection,
functor-valued derivative identity, representation theorem, or global additivity.
-/

noncomputable section
namespace VasiuICM.TruncatedPolynomialNilEvaluation
open TruncatedPolynomialNilAlgebra
universe uA uσ uX
variable (A : Type uA) [CommRing A]

/-- The actual target multiplication law implies the actual augmentation
kernel has square zero. The Unitization X*X term is used, then killed by hmul. -/
theorem augmentation_square_zero_of_mul_zero
    (X : AugmentationNilAlgebra.{uA,uX} A)
    (hmul : ∀ x y : X, x * y = 0) :
    (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) ^ 2 = ⊥ := by
  apply bot_unique
  rw [pow_two]
  apply Ideal.mul_le.mpr
  intro x hx y hy
  have hx0 : x.fst = 0 := hx
  have hy0 : y.fst = 0 := hy
  change x * y = 0
  apply Unitization.ext
  · simp only [Unitization.fst_mul, hx0, hy0, zero_mul, Unitization.fst_zero]
  · simp only [Unitization.snd_mul, hx0, hy0, zero_smul, hmul, add_zero,
      Unitization.snd_zero]

/-- Every stage j has exponent j+2, and its bound is derived from square zero.
No nilpotence witness is selected and no higher bound is assumed. -/
theorem firstOrderTargetBound
    (X : AugmentationNilAlgebra.{uA,uX} A)
    (h2 : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) ^ 2 = ⊥)
    (j : ℕ) :
    (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) ^ ((j + 1) + 1) = ⊥ := by
  apply le_antisymm _ bot_le
  exact (Ideal.pow_le_pow_right
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le j)))).trans (le_of_eq h2)

variable (σ : Type uσ)

/-- The literal finite composite of the actual adjacent quotient-ideal maps.
The construction works for an arbitrary variable index type σ. -/
def toFirstOrder : (j : ℕ) → object A σ (j + 1) →ₙₐ[A] object A σ 1
  | 0 => NonUnitalAlgHom.id A (object A σ 1)
  | j + 1 => (toFirstOrder j).comp (step A σ (j + 1))

@[simp] theorem toFirstOrder_zero :
    toFirstOrder A σ 0 = NonUnitalAlgHom.id A (object A σ 1) := rfl

/-- This is the actual step composition, not a separately chosen quotient map. -/
theorem toFirstOrder_succ (j : ℕ) :
    toFirstOrder A σ (j + 1) =
      (toFirstOrder A σ j).comp (step A σ (j + 1)) := rfl

@[simp] theorem toFirstOrder_mkIdeal (j : ℕ) (p : variableIdeal A σ) :
    toFirstOrder A σ j (mkIdeal A σ (j + 1) p) = mkIdeal A σ 1 p := by
  induction j with
  | zero => rfl
  | succ j ih =>
      change toFirstOrder A σ j
        (step A σ (j + 1) (mkIdeal A σ ((j + 1) + 1) p)) = _
      rw [step_mkIdeal]
      exact ih

@[simp] theorem toFirstOrder_generator (j : ℕ) (i : σ) :
    toFirstOrder A σ j (generator A σ (j + 1) i) = generator A σ 1 i :=
  toFirstOrder_mkIdeal A σ j ⟨MvPolynomial.X i, Ideal.subset_span ⟨i, rfl⟩⟩

/-- The first-order projection is surjective on actual ideal representatives. -/
theorem toFirstOrder_surjective (j : ℕ) :
    Function.Surjective (toFirstOrder A σ j) := by
  intro x
  obtain ⟨p, rfl⟩ := mkIdeal_surjective A σ 1 x
  exact ⟨mkIdeal A σ (j + 1) p, toFirstOrder_mkIdeal A σ j p⟩

variable (X : AugmentationNilAlgebra.{uA,uX} A) (v : σ → X)
  (h2 : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) ^ 2 = ⊥)

/-- Native hom equality. The proof iterates the accepted adjacent-degree
coherence theorem along exactly the steps defining toFirstOrder. -/
theorem evaluation_comp_toFirstOrder (j : ℕ) :
    (evaluation A σ X v 1 h2).comp (toFirstOrder A σ j) =
      evaluation A σ X v (j + 1) (firstOrderTargetBound A X h2 j) := by
  have pointwise : ∀ (k : ℕ) (x : object A σ (k + 1)),
      evaluation A σ X v 1 h2 (toFirstOrder A σ k x) =
        evaluation A σ X v (k + 1) (firstOrderTargetBound A X h2 k) x := by
    intro k
    induction k with
    | zero =>
        intro x
        rfl
    | succ k ih =>
        intro x
        change evaluation A σ X v 1 h2
          (toFirstOrder A σ k (step A σ (k + 1) x)) = _
        exact (ih (step A σ (k + 1) x)).trans
          (evaluation_step_apply A σ X v (k + 1)
            (firstOrderTargetBound A X h2 k) (firstOrderTargetBound A X h2 (k + 1)) x)
  apply DFunLike.ext
  exact pointwise j

/-- Pointwise factorization with the higher-degree bound derived from h2. -/
theorem evaluation_firstOrderFactor_apply (j : ℕ) (x : object A σ (j + 1)) :
    evaluation A σ X v (j + 1) (firstOrderTargetBound A X h2 j) x =
      evaluation A σ X v 1 h2 (toFirstOrder A σ j x) :=
  (DFunLike.congr_fun (evaluation_comp_toFirstOrder A σ X v h2 j) x).symm

/-- Existing consumers can retain their bound proof. The stronger theorem above
requires no supplied higher-degree bound, and proof irrelevance gives this readback. -/
theorem evaluation_comp_toFirstOrder_bound (j : ℕ)
    (hpow : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) ^ ((j + 1) + 1) = ⊥) :
    (evaluation A σ X v 1 h2).comp (toFirstOrder A σ j) =
      evaluation A σ X v (j + 1) hpow := by
  exact (evaluation_comp_toFirstOrder A σ X v h2 j).trans
    (evaluation_bound_irrel A σ X v (j + 1) (firstOrderTargetBound A X h2 j) hpow)

/-- Primary actual-multiplication endpoint: every required augmentation bound is
derived from the law x*y=0 in the unchanged target algebra. -/
theorem evaluation_firstOrderFactor_mul_zero
    (hmul : ∀ x y : X, x * y = 0) (j : ℕ) :
    evaluation A σ X v (j + 1)
        (firstOrderTargetBound A X (augmentation_square_zero_of_mul_zero A X hmul) j) =
      (evaluation A σ X v 1 (augmentation_square_zero_of_mul_zero A X hmul)).comp
        (toFirstOrder A σ j) :=
  (evaluation_comp_toFirstOrder A σ X v
    (augmentation_square_zero_of_mul_zero A X hmul) j).symm

end VasiuICM.TruncatedPolynomialNilEvaluation

/- Full-type and axiom outputs are recorded in the separate focused receipts.
The commands themselves do not assert successful verification or acceptance. -/
set_option pp.universes true
set_option pp.explicit true
#check @VasiuICM.TruncatedPolynomialNilEvaluation.augmentation_square_zero_of_mul_zero
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.augmentation_square_zero_of_mul_zero
#check @VasiuICM.TruncatedPolynomialNilEvaluation.firstOrderTargetBound
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.firstOrderTargetBound
#check @VasiuICM.TruncatedPolynomialNilEvaluation.toFirstOrder
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.toFirstOrder
#check @VasiuICM.TruncatedPolynomialNilEvaluation.toFirstOrder_zero
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.toFirstOrder_zero
#check @VasiuICM.TruncatedPolynomialNilEvaluation.toFirstOrder_succ
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.toFirstOrder_succ
#check @VasiuICM.TruncatedPolynomialNilEvaluation.toFirstOrder_mkIdeal
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.toFirstOrder_mkIdeal
#check @VasiuICM.TruncatedPolynomialNilEvaluation.toFirstOrder_generator
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.toFirstOrder_generator
#check @VasiuICM.TruncatedPolynomialNilEvaluation.toFirstOrder_surjective
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.toFirstOrder_surjective
#check @VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_comp_toFirstOrder
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_comp_toFirstOrder
#check @VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_firstOrderFactor_apply
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_firstOrderFactor_apply
#check @VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_comp_toFirstOrder_bound
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_comp_toFirstOrder_bound
#check @VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_firstOrderFactor_mul_zero
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_firstOrderFactor_mul_zero
