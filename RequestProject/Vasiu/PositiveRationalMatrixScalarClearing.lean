import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Clear rational scalar denominators before mapping to
an arbitrary rational algebra. No division operation on the target ring is
assumed, and ordered matrix multiplication is never rearranged. -/
noncomputable section
namespace VasiuICM

theorem positiveRationalMatrixScalarClearing
    {S : Type*} [CommRing S] [Algebra ℚ S]
    {ι κ : Type*} (a b a' b' : ℕ) (hb : 0<b) (hb' : 0<b')
    (X Y : Matrix ι κ S)
    (h : algebraMap ℚ S ((a:ℚ)/(b:ℚ)) • X =
      algebraMap ℚ S ((a':ℚ)/(b':ℚ)) • Y) :
    (a*b':S) • X = (a'*b:S) • Y := by
  have hbQ : (b:ℚ)≠0 := by exact_mod_cast hb.ne'
  have hbQ' : (b':ℚ)≠0 := by exact_mod_cast hb'.ne'
  have hl : ((b:ℚ)*(b':ℚ))*((a:ℚ)/(b:ℚ)) = ((a*b':ℕ):ℚ) := by
    push_cast
    field_simp [hbQ, hbQ'] <;> ring
  have hr : ((b:ℚ)*(b':ℚ))*((a':ℚ)/(b':ℚ)) = ((a'*b:ℕ):ℚ) := by
    push_cast
    field_simp [hbQ, hbQ'] <;> ring
  have hs := congrArg (fun Z : Matrix ι κ S =>
    algebraMap ℚ S ((b:ℚ)*(b':ℚ)) • Z) h
  try dsimp only at hs
  rw [smul_smul, smul_smul, ← map_mul, ← map_mul, hl, hr, map_natCast, map_natCast] at hs
  simpa only [Nat.cast_mul] using! hs

theorem orderedMatrix_scalar_mul
    {S : Type*} [CommRing S] {ι κ ν : Type*} [Fintype κ]
    (r s : S) (X : Matrix ι κ S) (Y : Matrix κ ν S) :
    (r • X)*(s • Y) = (r*s) • (X*Y) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem orderedMatrix_rationalScalar_mul
    {S : Type*} [CommRing S] [Algebra ℚ S]
    {ι κ ν : Type*} [Fintype κ]
    (r s : ℚ) (X : Matrix ι κ S) (Y : Matrix κ ν S) :
    (algebraMap ℚ S r • X)*(algebraMap ℚ S s • Y) =
      algebraMap ℚ S (r*s) • (X*Y) := by
  rw [orderedMatrix_scalar_mul, map_mul]

end VasiuICM
#print axioms VasiuICM.positiveRationalMatrixScalarClearing
#print axioms VasiuICM.orderedMatrix_scalar_mul
#print axioms VasiuICM.orderedMatrix_rationalScalar_mul
