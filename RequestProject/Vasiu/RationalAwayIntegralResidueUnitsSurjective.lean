import RequestProject.Vasiu.RationalAwayIntegralUnitPatch
import RequestProject.Vasiu.RationalAwayIntegralResidueKernel

/-! Actual unit-surjectivity of the away-integral residue map, obtained by
patching a natural representative at the primes dividing N. -/
-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM

theorem rationalAwayIntegralResidue_units_surjective (p : ℕ) (hp : p.Prime)
    (N : ℕ) (hN : N ≠ 0) (hNp : Nat.Coprime N p) :
    Function.Surjective (Units.map (rationalAwayIntegralResidue p hp N hN hNp).toMonoidHom) := by
  letI : NeZero N := ⟨hN⟩
  intro u
  let d : ℕ := u.val.val
  have hd : Nat.Coprime d N := by
    apply (ZMod.isUnit_iff_coprime d N).mp
    change IsUnit ((u.val.val : ℕ) : ZMod N)
    rw [ZMod.natCast_zmod_val]
    exact u.isUnit
  have hx := rationalAwayIntegralUnitPatch_isUnit p N d hd
  obtain ⟨v,hv⟩ := hx
  refine ⟨v,?_⟩
  apply Units.ext
  change rationalAwayIntegralResidue p hp N hN hNp v.val = u.val
  rw [hv]
  have hz := (rationalAwayIntegralResidue_eq_zero_iff_dvd p hp N hN hNp _).mpr
    (rationalAwayIntegralUnitPatch_sub_dvd p N d hN)
  rw [map_sub,map_natCast,sub_eq_zero] at hz
  exact hz.trans (ZMod.natCast_zmod_val u.val)

end VasiuICM
#print axioms VasiuICM.rationalAwayIntegralResidue_units_surjective
