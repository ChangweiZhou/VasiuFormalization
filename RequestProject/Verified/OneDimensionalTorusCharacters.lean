import Mathlib.Algebra.CharP.Defs
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# One-dimensional torus characters in Vasiu, Addenda and Errata §AE.3

This file formalizes the character arithmetic used in AE.3's definition of an
elementary `p`-Lie-recoverable torus representation.  Characters of `G_m` are
integers, their differentials are integer scalars, and noncongruence modulo the
residue characteristic makes their difference a unit in a local base ring.
-/

namespace VasiuICM

universe uR

/-- **Differential of the character `t ↦ t^m` in AE.3.**  For a
one-dimensional split torus, the differential of the integer character `m`
acts by the scalar obtained from `m` in the coefficient ring. -/
def torusCharacterDifferential (R : Type uR) [CommRing R] (m : ℤ) : R := m

/-- **Residue-characteristic injectivity used in AE.3.**  If two integer
characters are not congruent modulo the residue characteristic `p`, then their
differential scalars in a field of characteristic `p` are distinct. -/
theorem torusCharacterDifferential_ne_of_not_dvd_sub
    {k : Type*} [Field k] (p : ℕ) [CharP k p] {m n : ℤ}
    (h : ¬ (p : ℤ) ∣ m - n) :
    torusCharacterDifferential k m ≠ torusCharacterDifferential k n := by
  unfold torusCharacterDifferential
  by_contra heq
  apply h
  have : ((m - n : ℤ) : k) = 0 := by simp [heq]
  exact (CharP.intCast_eq_zero_iff k p (m - n)).mp this

/-- **Local unit criterion for elementary `p`-Lie recoverability in AE.3.**
Over a local ring whose residue field has characteristic `p`, a character
difference not divisible by `p` maps to a unit.  This is the precise local
statement; it does not assert that arbitrary nonzero integers are units in an
arbitrary `ℤ_(p)`-algebra. -/
theorem isUnit_intCast_of_residueChar_not_dvd
    {R : Type uR} [CommRing R] [IsLocalRing R] (p : ℕ)
    [CharP (IsLocalRing.ResidueField R) p] {z : ℤ}
    (h : ¬ (p : ℤ) ∣ z) : IsUnit (z : R) := by
  have hne : IsLocalRing.residue R (z : R) ≠ 0 := by
    have : IsLocalRing.residue R (z : R) = (z : IsLocalRing.ResidueField R) := rfl
    rw [this]
    simp [CharP.intCast_eq_zero_iff, h]
  have hkm : RingHom.ker (IsLocalRing.residue R) = IsLocalRing.maximalIdeal R := IsLocalRing.ker_residue
  have hnotin : (z : R) ∉ IsLocalRing.maximalIdeal R := by
    rw [← hkm]
    exact fun hzero => hne (RingHom.mem_ker.mp hzero)
  exact IsLocalRing.notMem_maximalIdeal.mp hnotin

/-- **Unit separation of two AE.3 integer characters.**  Nondivisibility of
their difference by the residue characteristic gives an integral unit
separating their Lie eigenvalues. -/
theorem isUnit_torusCharacterDifferential_sub
    {R : Type uR} [CommRing R] [IsLocalRing R] (p : ℕ)
    [CharP (IsLocalRing.ResidueField R) p] {m n : ℤ}
    (h : ¬ (p : ℤ) ∣ m - n) :
    IsUnit (torusCharacterDifferential R m - torusCharacterDifferential R n) := by
  show IsUnit ((m : R) - (n : R))
  have : (m : R) - (n : R) = ((m - n : ℤ) : R) := by simp
  rw [this]
  exact @isUnit_intCast_of_residueChar_not_dvd R _ _ p _ (m - n) h

end VasiuICM

#print axioms VasiuICM.torusCharacterDifferential_ne_of_not_dvd_sub
#print axioms VasiuICM.isUnit_intCast_of_residueChar_not_dvd
#print axioms VasiuICM.isUnit_torusCharacterDifferential_sub
