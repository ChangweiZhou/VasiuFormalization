import RequestProject.Reuse.WittCharPTruncatedPolynomialLifts
/-! Full original-context/native-map consumers. -/
noncomputable section
namespace VasiuICM.WittCharPTruncatedPolynomialLifts.Consumer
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


-- Actual bundled functor maps: no assumed functor-surjectivity field.
example (T U : AugmentationNilAlgebra.{uA,uT} A) (φ : T ⟶ U)
    (hφ : Function.Surjective φ) : Function.Surjective
    ((((wittCharPRestrictedWindowNilFunctor.{uA,uk,uT,uP} p A k ρ hρ n hn).obj X).map φ).hom) :=
  map_surjective p A k ρ hρ n hn X T U φ hφ

-- Exact native chosen-bound map readback, retaining X's quotient-module instance.
example (T U : AugmentationNilAlgebra.{uA,uT} A) (φ : T ⟶ U) :
    letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
      X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge;
    (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uT,uP} p A k ρ hρ n hn).obj X).map φ).hom =
      wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn T T.nilpotent
        X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
        U U.nilpotent φ X.quotient_projective := rfl

example (r j : ℕ) : test A r j = TruncatedPolynomialNilAlgebra.finiteObject A r (j + 1) := rfl
example (r : ℕ) : (test A r 0).carrier =
    Ideal.map (Ideal.Quotient.mk
      ((TruncatedPolynomialNilAlgebra.variableIdeal A (Fin r)) ^ 2))
      (TruncatedPolynomialNilAlgebra.variableIdeal A (Fin r)) := rfl
example (r j : ℕ) : value p A k ρ hρ n hn X r j =
    ((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X).obj
      (TruncatedPolynomialNilAlgebra.finiteObject A r (j + 1)) := rfl
example (r j : ℕ) : transition p A k ρ hρ n hn X r j =
    (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X).map
      (TruncatedPolynomialNilAlgebra.step A (Fin r) (j + 1))).hom := rfl
example (r j : ℕ) : Function.Surjective (transition p A k ρ hρ n hn X r j) :=
  transition_surjective p A k ρ hρ n hn X r j
example (r j : ℕ) (u : value p A k ρ hρ n hn X r j) :
    chooseLift p A k ρ hρ n hn X r j u =
      Classical.choose (transition_surjective p A k ρ hρ n hn X r j u) := rfl
example (r j : ℕ) (u : value p A k ρ hρ n hn X r j) :
    transition p A k ρ hρ n hn X r j (chooseLift p A k ρ hρ n hn X r j u) = u :=
  chooseLift_spec p A k ρ hρ n hn X r j u
example (r : ℕ) (u1 : value p A k ρ hρ n hn X r 0) :
    sequence p A k ρ hρ n hn X r u1 =
      Nat.rec u1 (fun j u => chooseLift p A k ρ hρ n hn X r j u) := rfl
example (r : ℕ) (u1 : value p A k ρ hρ n hn X r 0) :
    sequence p A k ρ hρ n hn X r u1 0 = u1 := sequence_zero p A k ρ hρ n hn X r u1
example (r : ℕ) (u1 : value p A k ρ hρ n hn X r 0) (j : ℕ) :
    sequence p A k ρ hρ n hn X r u1 (j + 1) =
      chooseLift p A k ρ hρ n hn X r j (sequence p A k ρ hρ n hn X r u1 j) :=
  sequence_succ p A k ρ hρ n hn X r u1 j
example (r : ℕ) (u1 : value p A k ρ hρ n hn X r 0) (j : ℕ) :
    transition p A k ρ hρ n hn X r j (sequence p A k ρ hρ n hn X r u1 (j + 1)) =
      sequence p A k ρ hρ n hn X r u1 j := sequence_compatible p A k ρ hρ n hn X r u1 j

-- Literal functor equation, rather than only a wrapper equation.
example (r : ℕ) (u1 : value p A k ρ hρ n hn X r 0) (j : ℕ) :
    ((((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X).map
      (TruncatedPolynomialNilAlgebra.step A (Fin r) (j + 1))).hom)
      (sequence p A k ρ hρ n hn X r u1 (j + 1)) =
        sequence p A k ρ hρ n hn X r u1 j := sequence_compatible p A k ρ hρ n hn X r u1 j
example (r : ℕ) (u1 : value p A k ρ hρ n hn X r 0) :
    ∃ u : (j : ℕ) → value p A k ρ hρ n hn X r j,
      u 0 = u1 ∧ ∀ j, transition p A k ρ hρ n hn X r j (u (j + 1)) = u j :=
  exists_compatible_sequence p A k ρ hρ n hn X r u1
end VasiuICM.WittCharPTruncatedPolynomialLifts.Consumer
