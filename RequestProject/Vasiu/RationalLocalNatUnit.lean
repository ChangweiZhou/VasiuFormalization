import RequestProject.Vasiu.RationalAwayPlacePrimeCoprime
import Mathlib.NumberTheory.Padics.RingHoms

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open IsDedekindDomain
namespace VasiuICM

theorem rationalLocal_nat_isUnit (v : HeightOneSpectrum ℤ) (d : ℕ)
    (hd : Nat.Coprime d (Rat.HeightOneSpectrum.primesEquiv v).val) :
    IsUnit (d : v.adicCompletionIntegers ℚ) := by
  letI : Algebra ℤ (v.adicCompletionIntegers ℚ) := Ring.toIntAlgebra _
  letI : Fact (Rat.HeightOneSpectrum.primesEquiv v).val.Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩
  let e := Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v
  have hu : IsUnit (e (d : v.adicCompletionIntegers ℚ)) := by
    rw [map_natCast,PadicInt.isUnit_iff,PadicInt.norm_natCast_eq_one_iff]
    exact hd.symm
  have h := hu.map e.symm.toRingEquiv.toRingHom
  change IsUnit (e.symm (e (d : v.adicCompletionIntegers ℚ))) at h
  rw [e.symm_apply_apply] at h
  exact h

end VasiuICM
#print axioms VasiuICM.rationalLocal_nat_isUnit
