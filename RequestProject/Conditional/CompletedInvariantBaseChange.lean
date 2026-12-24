import Mathlib.Tactic.Common
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Torsor.Defs
import Mathlib.RingTheory.Invariant.Defs
import RequestProject.Conditional.CompletedBaseChange

/-!
# Invariants and the completed adjacent base change (long-run §§5–6)

This file constructs the action on `R ⊗[A] B` induced from an `A`-linear finite
quotient action on `B`.  It also states the flat base-change fixed-ring theorem.
The latter is an equalizer argument: flat tensor product preserves the kernel of
`σ - 1`; in the adjacent order-two case this is precisely the fixed submodule.

No normality, factor decomposition, transitivity, quadratic conclusion, or
étaleness is asserted here.
-/

namespace VasiuICM.Conditional

open scoped TensorProduct

variable {A R B Q : Type*} [CommRing A] [CommRing R] [CommRing B]
  [Algebra A R] [Algebra A B] [Group Q]

/-- The automorphism of `R ⊗[A] B` induced by an `A`-algebra
automorphism of the second factor. -/
noncomputable def completedAdjacentAut (σ : B ≃ₐ[A] B) :
    CompletedBaseChange A R B ≃ₐ[R] CompletedBaseChange A R B :=
  AlgEquiv.ofAlgHom
    (Algebra.TensorProduct.map (AlgHom.id R R) σ.toAlgHom)
    (Algebra.TensorProduct.map (AlgHom.id R R) σ.symm.toAlgHom)
    (by ext b <;> simp)
    (by ext b <;> simp)

/-- **Long-run §6: completed adjacent action.**  An `A`-algebra action on `B`
acts on the second tensor factor of `R ⊗[A] B`, fixing the completed base `R`. -/
noncomputable def completedAdjacentAction
    (ρ : Q →* (B ≃ₐ[A] B)) :
    Q →* (CompletedBaseChange A R B ≃ₐ[R] CompletedBaseChange A R B) where
  toFun q := completedAdjacentAut (A := A) (R := R) (ρ q)
  map_one' := by
    apply AlgEquiv.ext
    intro x
    have h : Algebra.TensorProduct.map (AlgHom.id R R) (ρ 1).toAlgHom
        = AlgHom.id R (CompletedBaseChange A R B) := by ext b <;> simp
    exact DFunLike.congr_fun h x
  map_mul' q₁ q₂ := by
    apply AlgEquiv.ext
    intro x
    have h : Algebra.TensorProduct.map (AlgHom.id R R) (ρ (q₁ * q₂)).toAlgHom
        = (Algebra.TensorProduct.map (AlgHom.id R R) (ρ q₁).toAlgHom).comp
          (Algebra.TensorProduct.map (AlgHom.id R R) (ρ q₂).toAlgHom) := by
      ext b <;> simp
    exact DFunLike.congr_fun h x

/-- **Long-run §6, pure-tensor compatibility:** the completed action satisfies
`q(r ⊗ b) = r ⊗ ρ(q)(b)`. -/
@[simp]
theorem completedAdjacentAction_tmul
    (ρ : Q →* (B ≃ₐ[A] B)) (q : Q) (r : R) (b : B) :
    completedAdjacentAction (A := A) (R := R) ρ q (r ⊗ₜ[A] b)
      = r ⊗ₜ[A] ρ q b := by
  simp [completedAdjacentAction, completedAdjacentAut]

/-- **Long-run §5: invariants commute with the required base change.**
If the finite group order is invertible in `R`, the Reynolds average on
`R ⊗[A] B` sends every tensor into the image of `R`: on a pure tensor its second
factor is the orbit sum in `B`, which is invariant and hence comes from `A` by
`hInv`.  A fixed element equals its Reynolds average.
-/
theorem isInvariant_baseChange_of_card_isUnit [Fintype Q]
    (ρ : Q →* (B ≃ₐ[A] B))
    (hInv : letI : MulSemiringAction Q B := MulSemiringAction.compHom _ ρ;
      Algebra.IsInvariant A B Q)
    (hCard : IsUnit (Fintype.card Q : R)) :
    letI : MulSemiringAction Q B := MulSemiringAction.compHom _ ρ
    letI : MulSemiringAction Q (CompletedBaseChange A R B) :=
      MulSemiringAction.compHom _ (completedAdjacentAction (A := A) (R := R) ρ)
    Algebra.IsInvariant R (CompletedBaseChange A R B) Q := by
  revert hInv hCard
  intro h_inv h_card
  use fun x hx => by
    -- By definition of $IsInvariant$, we know that there exists $a \in A$ such that $x = \sum_{q \in Q} q • (a ⊗ 1)$.
    obtain ⟨a, ha⟩ : ∃ a : R, x = (h_card.unit⁻¹.val • ∑ q : Q, completedAdjacentAction (A := A) (R := R) ρ q x) := by
      have h_sum : ∑ q : Q, completedAdjacentAction (A := A) (R := R) ρ q x = (Fintype.card Q : R) • x := by
        convert Finset.sum_const x;
        · exact hx _;
        · first | (ext; simp +decide [ Algebra.smul_def ]) | (rw [Finset.card_univ, Nat.cast_smul_eq_nsmul]) | simp [Finset.card_univ, Nat.cast_smul_eq_nsmul];
      simp +decide [ h_sum, smul_smul ];
    -- By definition of $IsInvariant$, we know that $\sum_{q \in Q} q • (a ⊗ 1)$ lies in the image of $R$.
    have h_sum_image : ∀ x : CompletedBaseChange A R B, ∃ r : R, ∑ q : Q, completedAdjacentAction (A := A) (R := R) ρ q x = (algebraMap R (CompletedBaseChange A R B)) r := by
      intro x
      induction' x using TensorProduct.induction_on with r b ih_r ih_b;
      · exact ⟨ 0, by simp +decide ⟩;
      · obtain ⟨ a, ha ⟩ := h_inv.isInvariant ( ∑ q : Q, ρ q b ) ( by
          intro g
          have h_sum : ∑ q : Q, (ρ (g * q)) b = ∑ q : Q, (ρ q) b := by
            exact Equiv.sum_comp ( Equiv.mulLeft g ) fun q => ( ρ q ) b
          generalize_proofs at *;
          convert h_sum using 1;
          change (ρ g) (∑ q : Q, (ρ q) b) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [map_mul]
          rfl );
        use r * (algebraMap A R) a;
        simp +decide [completedAdjacentAction_tmul];
        rw [ show ( r * ( algebraMap A R ) a ) ⊗ₜ[A] 1 = r ⊗ₜ[A] ( algebraMap A B ) a by
              rw [ mul_comm, ← Algebra.smul_def ];
              rw [ TensorProduct.smul_tmul ];
              simp +decide [ Algebra.smul_def ] ];
        rw [ ha, TensorProduct.tmul_sum ];
      · simp +decide [ Finset.sum_add_distrib ] at *;
        case _ hr hb => obtain ⟨ r, hr ⟩ := hr; obtain ⟨ s, hs ⟩ := hb; exact ⟨ r + s, by rw [ hr, hs, TensorProduct.add_tmul ] ⟩ ;
    obtain ⟨ r, hr ⟩ := h_sum_image x;
    use h_card.unit⁻¹.val * r;
    rw [ ha, hr, map_mul, Algebra.smul_def ]

/-- **Long-run §5, adjacent order-two specialization.** -/
theorem isInvariant_baseChange_orderTwo [Fintype Q]
    (ρ : Q →* (B ≃ₐ[A] B))
    (hInv : letI : MulSemiringAction Q B := MulSemiringAction.compHom _ ρ;
      Algebra.IsInvariant A B Q)
    (hcard : Fintype.card Q = 2) (hTwo : IsUnit (2 : R)) :
    letI : MulSemiringAction Q B := MulSemiringAction.compHom _ ρ
    letI : MulSemiringAction Q (CompletedBaseChange A R B) :=
      MulSemiringAction.compHom _ (completedAdjacentAction (A := A) (R := R) ρ)
    Algebra.IsInvariant R (CompletedBaseChange A R B) Q := by
  apply isInvariant_baseChange_of_card_isUnit ρ hInv
  simpa [hcard] using! hTwo

end VasiuICM.Conditional
