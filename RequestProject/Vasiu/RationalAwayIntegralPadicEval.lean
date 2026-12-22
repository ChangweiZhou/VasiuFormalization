import RequestProject.Vasiu.RationalAwayPrimePowerResidue

/-! Opaque native local evaluation isolates dependent completion equivalences
from the prime-power residue readback. The original residue constructor is retained. -/
-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM
local instance (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

def rationalAwayIntegralPadicEval (p : ℕ) (hp : p.Prime)
    (q : Nat.Primes) (hq : q.val ≠ p) :
    RationalAwayFromPIntegralProduct p →+* PadicInt q.val :=
  (rationalPrimeCompletionEquiv q).symm.toRingHom.comp
    (Pi.evalRingHom (fun v : RationalAwayFromPPlaces p => v.val.adicCompletionIntegers ℚ)
      (rationalAwayPrimePlace p hp q hq))

theorem rationalAwayIntegralPrimePowerResidue_eq_comp (p : ℕ) (hp : p.Prime)
    (q : Nat.Primes) (hq : q.val ≠ p) (k : ℕ) :
    rationalAwayIntegralPrimePowerResidue p hp q hq k =
      (PadicInt.toZModPow k).comp (rationalAwayIntegralPadicEval p hp q hq) := rfl

theorem rationalAwayIntegralPrimePowerResidue_apply_eval (p : ℕ) (hp : p.Prime)
    (q : Nat.Primes) (hq : q.val ≠ p) (k : ℕ)
    (x : RationalAwayFromPIntegralProduct p) :
    rationalAwayIntegralPrimePowerResidue p hp q hq k x =
      PadicInt.toZModPow k (rationalAwayIntegralPadicEval p hp q hq x) :=
  congrArg (fun f : RationalAwayFromPIntegralProduct p →+* ZMod (q.val ^ k) => f x)
    (rationalAwayIntegralPrimePowerResidue_eq_comp p hp q hq k)

end VasiuICM
#print axioms VasiuICM.rationalAwayIntegralPadicEval
#print axioms VasiuICM.rationalAwayIntegralPrimePowerResidue_eq_comp
#print axioms VasiuICM.rationalAwayIntegralPrimePowerResidue_apply_eval
