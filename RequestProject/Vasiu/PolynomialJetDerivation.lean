import RequestProject.Vasiu.PolynomialOneExtraJetDerivative
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Actual K-derivation BETWEEN consecutive polynomial jet precisions.
The target Q_N carries the source Q_(N+1)-action through literal quotient reduction.
Native Derivation.liftOfSurjective only concerns endoderivations, so the
well-defined map is descended using the checked derivative quotient congruence.
New adapter; focused verification recorded separately. -/
noncomputable section
namespace VasiuICM.PolynomialJet
variable (K : Type*) [CommRing K]

theorem xPowerIdeal_succ_le (N : ℕ) :
    xPowerIdeal K (N + 1) ≤ xPowerIdeal K N := by
  apply Ideal.span_le.mpr
  intro p hp
  obtain rfl := Set.mem_singleton_iff.mp hp
  exact Ideal.mem_span_singleton.mpr
    (pow_dvd_pow (Polynomial.X : Polynomial K) (Nat.le_succ N))

def jetReduction (N : ℕ) :
    (Polynomial K ⧸ xPowerIdeal K (N + 1)) →ₐ[K]
      (Polynomial K ⧸ xPowerIdeal K N) :=
  Ideal.quotientMapₐ (xPowerIdeal K N) (AlgHom.id K (Polynomial K))
    (by simpa using! xPowerIdeal_succ_le K N)

@[simp] theorem jetReduction_mk (N : ℕ) (p : Polynomial K) :
    jetReduction K N (Ideal.Quotient.mk (xPowerIdeal K (N + 1)) p) =
      Ideal.Quotient.mk (xPowerIdeal K N) p := rfl

def jetDerivativeFun (N : ℕ)
    (q : Polynomial K ⧸ xPowerIdeal K (N + 1)) :
    Polynomial K ⧸ xPowerIdeal K N :=
  Quotient.liftOn q
    (fun p => Ideal.Quotient.mk (xPowerIdeal K N) (Polynomial.derivative p))
    (fun _ _ h => derivative_quotient_congr N (Quotient.sound h))

@[simp] theorem jetDerivativeFun_mk (N : ℕ) (p : Polynomial K) :
    jetDerivativeFun K N (Ideal.Quotient.mk (xPowerIdeal K (N + 1)) p) =
      Ideal.Quotient.mk (xPowerIdeal K N) (Polynomial.derivative p) := rfl

/-- The genuine derivation from precision N+1 into precision N, not an
endomorphism derivation of either truncated ring. -/
def jetDerivative (N : ℕ) :
    letI := (jetReduction K N).toRingHom.toAlgebra
    Derivation K (Polynomial K ⧸ xPowerIdeal K (N + 1))
      (Polynomial K ⧸ xPowerIdeal K N) := by
  letI := (jetReduction K N).toRingHom.toAlgebra
  refine
    { toFun := jetDerivativeFun K N
      map_add' := ?_
      map_smul' := ?_
      map_one_eq_zero' := ?_
      leibniz' := ?_ }
  · intro a b
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    change Ideal.Quotient.mk _ (Polynomial.derivative (p + q)) = _
    simp [Polynomial.derivative_add]
  · intro k a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    change Ideal.Quotient.mk (xPowerIdeal K N) (Polynomial.derivative (k • p)) =
      k • Ideal.Quotient.mk (xPowerIdeal K N) (Polynomial.derivative p)
    rw [Polynomial.derivative_smul]
    exact (Ideal.Quotient.mkₐ K (xPowerIdeal K N)).toLinearMap.map_smul k (Polynomial.derivative p)
  · change Ideal.Quotient.mk (xPowerIdeal K N) (Polynomial.derivative 1) = 0
    simp
  · intro a b
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    change Ideal.Quotient.mk (xPowerIdeal K N) (Polynomial.derivative (p * q)) =
      Ideal.Quotient.mk (xPowerIdeal K N) p *
        Ideal.Quotient.mk (xPowerIdeal K N) (Polynomial.derivative q) +
      Ideal.Quotient.mk (xPowerIdeal K N) q *
        Ideal.Quotient.mk (xPowerIdeal K N) (Polynomial.derivative p)
    simp [Polynomial.derivative_mul, mul_comm, add_comm]

@[simp] theorem jetDerivative_mk (N : ℕ) (p : Polynomial K) :
    letI := (jetReduction K N).toRingHom.toAlgebra
    jetDerivative K N (Ideal.Quotient.mk (xPowerIdeal K (N + 1)) p) =
      Ideal.Quotient.mk (xPowerIdeal K N) (Polynomial.derivative p) := rfl

end VasiuICM.PolynomialJet
#print axioms VasiuICM.PolynomialJet.jetDerivative
#print axioms VasiuICM.PolynomialJet.jetDerivative_mk

