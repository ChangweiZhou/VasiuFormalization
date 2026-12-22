import RequestProject.Vasiu.RationalAwayPrimePowerResidue
import Mathlib.Data.ZMod.QuotientRing

/-! Actual prime-to-p arbitrary-integer residue ring map on the original
away integral product, constructed from native prime-power maps and CRT.
Coprimality with p is retained; no all-original-index identification is made. -/
-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM

def rationalResidueFactorPrime (N : ℕ) (q : N.primeFactors) : Nat.Primes :=
  ⟨q.val,Nat.prime_of_mem_primeFactors q.property⟩

theorem rationalResidueFactorPrime_ne (p : ℕ) (hp : p.Prime) (N : ℕ)
    (hNp : Nat.Coprime N p) (q : N.primeFactors) :
    (rationalResidueFactorPrime N q).val ≠ p := by
  intro h
  have hd := Nat.dvd_of_mem_primeFactors q.property
  change q.val = p at h
  rw [h] at hd
  exact (hp.coprime_iff_not_dvd.mp hNp.symm) hd

def rationalAwayIntegralResidue (p : ℕ) (hp : p.Prime) (N : ℕ)
    (hN : N ≠ 0) (hNp : Nat.Coprime N p) :
    RationalAwayFromPIntegralProduct p →+* ZMod N :=
  (ZMod.equivPi N hN).symm.toRingHom.comp (Pi.ringHom fun q : N.primeFactors =>
    rationalAwayIntegralPrimePowerResidue p hp (rationalResidueFactorPrime N q)
      (rationalResidueFactorPrime_ne p hp N hNp q) (N.factorization q.val))

theorem rationalAwayIntegralResidue_component (p : ℕ) (hp : p.Prime) (N : ℕ)
    (hN : N ≠ 0) (hNp : Nat.Coprime N p)
    (x : RationalAwayFromPIntegralProduct p) (q : N.primeFactors) :
    (ZMod.equivPi N hN (rationalAwayIntegralResidue p hp N hN hNp x)) q =
      rationalAwayIntegralPrimePowerResidue p hp (rationalResidueFactorPrime N q)
        (rationalResidueFactorPrime_ne p hp N hNp q) (N.factorization q.val) x := by
  change (ZMod.equivPi N hN ((ZMod.equivPi N hN).symm _)) q = _
  rw [RingEquiv.apply_symm_apply]
  rfl

theorem rationalAwayIntegralResidue_surjective (p : ℕ) (hp : p.Prime) (N : ℕ)
    (hN : N ≠ 0) (hNp : Nat.Coprime N p) :
    Function.Surjective (rationalAwayIntegralResidue p hp N hN hNp) :=
  ZMod.ringHom_surjective _

end VasiuICM
#print axioms VasiuICM.rationalAwayIntegralResidue
#print axioms VasiuICM.rationalAwayIntegralResidue_component
#print axioms VasiuICM.rationalAwayIntegralResidue_surjective
