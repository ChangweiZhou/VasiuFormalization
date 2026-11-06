import RequestProject.Reuse.TruncatedPolynomialNilAlgebra
import RequestProject.Reuse.WittCharPRestrictedWindowNilFunctor
import RequestProject.Reuse.WittCharPUnitizationChosenKernelSequence

/-! Compatible lifts for the actual window nil functor.
The sequence starts in the image of m in S/m², not in S/m. Its starting
value is arbitrary and prescribed, not asserted to be a universal tangent
vector. This does not assert coordinates, a basis, or representation. -/
noncomputable section
namespace VasiuICM.WittCharPTruncatedPolynomialLifts
open CategoryTheory
universe uA uk uP uT
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
  (X : WeakFrameWindow.{uA,uP} (wittCharPRestrictedSubring p A k ρ hρ n hn)
    (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    (wittCharPRestrictedFrobenius p A k ρ hρ n hn)
    (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))

/-- Surjectivity is a conclusion of the existing actual chosen-cokernel theorem. -/
theorem map_surjective (T U : AugmentationNilAlgebra.{uA,uT} A)
    (φ : T ⟶ U) (hφ : Function.Surjective φ) :
    Function.Surjective
      ((((wittCharPRestrictedWindowNilFunctor.{uA,uk,uT,uP} p A k ρ hρ n hn).obj X).map φ).hom) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  exact wittCharPUnitizationChosenKernelMap_surjective p A k ρ hρ n hn
    T T.nilpotent X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
    U U.nilpotent φ hφ X.quotient_projective

/-- At index j this is the variable-ideal image in S/m^(j+2). -/
abbrev test (r j : ℕ) : AugmentationNilAlgebra.{uA,uA} A :=
  TruncatedPolynomialNilAlgebra.finiteObject A r (j + 1)

/-- The actual value of the bundled original-window nil functor. -/
abbrev value (r j : ℕ) :=
  ((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X).obj (test A r j)

/-- The actual functor image of the native adjacent quotient-ideal map. -/
def transition (r j : ℕ) :
    value p A k ρ hρ n hn X r (j + 1) →+ value p A k ρ hρ n hn X r j :=
  (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X).map
    (TruncatedPolynomialNilAlgebra.step A (Fin r) (j + 1))).hom

theorem transition_surjective (r j : ℕ) :
    Function.Surjective (transition p A k ρ hρ n hn X r j) :=
  map_surjective p A k ρ hρ n hn X (test A r (j + 1)) (test A r j)
    (TruncatedPolynomialNilAlgebra.step A (Fin r) (j + 1))
    (TruncatedPolynomialNilAlgebra.step_surjective A (Fin r) (j + 1))

/-- Choice is applied only to the proved surjectivity above. -/
def chooseLift (r j : ℕ) (u : value p A k ρ hρ n hn X r j) :
    value p A k ρ hρ n hn X r (j + 1) :=
  Classical.choose (transition_surjective p A k ρ hρ n hn X r j u)

theorem chooseLift_spec (r j : ℕ) (u : value p A k ρ hρ n hn X r j) :
    transition p A k ρ hρ n hn X r j (chooseLift p A k ρ hρ n hn X r j u) = u :=
  Classical.choose_spec (transition_surjective p A k ρ hρ n hn X r j u)

/-- A compatible sequence with the given first-order initial value. -/
def sequence (r : ℕ) (u1 : value p A k ρ hρ n hn X r 0) :
    (j : ℕ) → value p A k ρ hρ n hn X r j :=
  Nat.rec u1 (fun j u => chooseLift p A k ρ hρ n hn X r j u)

theorem sequence_zero (r : ℕ) (u1 : value p A k ρ hρ n hn X r 0) :
    sequence p A k ρ hρ n hn X r u1 0 = u1 := rfl

theorem sequence_succ (r : ℕ) (u1 : value p A k ρ hρ n hn X r 0) (j : ℕ) :
    sequence p A k ρ hρ n hn X r u1 (j + 1) =
      chooseLift p A k ρ hρ n hn X r j (sequence p A k ρ hρ n hn X r u1 j) := rfl

theorem sequence_compatible (r : ℕ) (u1 : value p A k ρ hρ n hn X r 0) (j : ℕ) :
    transition p A k ρ hρ n hn X r j (sequence p A k ρ hρ n hn X r u1 (j + 1)) =
      sequence p A k ρ hρ n hn X r u1 j :=
  chooseLift_spec p A k ρ hρ n hn X r j (sequence p A k ρ hρ n hn X r u1 j)

/-- Existence on the actual functor values, with the actual transition maps. -/
theorem exists_compatible_sequence (r : ℕ) (u1 : value p A k ρ hρ n hn X r 0) :
    ∃ u : (j : ℕ) → value p A k ρ hρ n hn X r j,
      u 0 = u1 ∧ ∀ j, transition p A k ρ hρ n hn X r j (u (j + 1)) = u j :=
  ⟨sequence p A k ρ hρ n hn X r u1, sequence_zero p A k ρ hρ n hn X r u1,
    sequence_compatible p A k ρ hρ n hn X r u1⟩

end VasiuICM.WittCharPTruncatedPolynomialLifts

set_option pp.universes true
#check @VasiuICM.WittCharPTruncatedPolynomialLifts.map_surjective
#print axioms VasiuICM.WittCharPTruncatedPolynomialLifts.map_surjective
#check @VasiuICM.WittCharPTruncatedPolynomialLifts.test
#print axioms VasiuICM.WittCharPTruncatedPolynomialLifts.test
#check @VasiuICM.WittCharPTruncatedPolynomialLifts.value
#print axioms VasiuICM.WittCharPTruncatedPolynomialLifts.value
#check @VasiuICM.WittCharPTruncatedPolynomialLifts.transition
#print axioms VasiuICM.WittCharPTruncatedPolynomialLifts.transition
#check @VasiuICM.WittCharPTruncatedPolynomialLifts.transition_surjective
#print axioms VasiuICM.WittCharPTruncatedPolynomialLifts.transition_surjective
#check @VasiuICM.WittCharPTruncatedPolynomialLifts.chooseLift
#print axioms VasiuICM.WittCharPTruncatedPolynomialLifts.chooseLift
#check @VasiuICM.WittCharPTruncatedPolynomialLifts.chooseLift_spec
#print axioms VasiuICM.WittCharPTruncatedPolynomialLifts.chooseLift_spec
#check @VasiuICM.WittCharPTruncatedPolynomialLifts.sequence
#print axioms VasiuICM.WittCharPTruncatedPolynomialLifts.sequence
#check @VasiuICM.WittCharPTruncatedPolynomialLifts.sequence_zero
#print axioms VasiuICM.WittCharPTruncatedPolynomialLifts.sequence_zero
#check @VasiuICM.WittCharPTruncatedPolynomialLifts.sequence_succ
#print axioms VasiuICM.WittCharPTruncatedPolynomialLifts.sequence_succ
#check @VasiuICM.WittCharPTruncatedPolynomialLifts.sequence_compatible
#print axioms VasiuICM.WittCharPTruncatedPolynomialLifts.sequence_compatible
#check @VasiuICM.WittCharPTruncatedPolynomialLifts.exists_compatible_sequence
#print axioms VasiuICM.WittCharPTruncatedPolynomialLifts.exists_compatible_sequence
