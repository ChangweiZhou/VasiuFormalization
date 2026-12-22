import RequestProject.Vasiu.OriginalCompatibleIntegralMatrixAssembly
import RequestProject.Vasiu.OriginalCompatibleCommonResidue
import RequestProject.Vasiu.PadicResidueIntegerCongruence

/-! Native reconstructed local entries have the prescribed congruence at every
prime power dividing ANY original level, not merely the chosen test levels. -/
-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
local instance (v : RationalAwayFromPPlaces p) :
    Fact (Rat.HeightOneSpectrum.primesEquiv v.val).val.Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v.val).property⟩

theorem originalCompatibleLocalMatrix_entry_sub_dvd
    (c : OriginalCompatibleThreeKernelGroup ((basePrime p hp).localRing))
    (v : RationalAwayFromPPlaces p)
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))
    (k : ℕ) (hik : (Rat.HeightOneSpectrum.primesEquiv v.val).val^k ∣ i.val.val)
    (a b : Fin 2) :
    ((Rat.HeightOneSpectrum.primesEquiv v.val).val : v.val.adicCompletionIntegers ℚ)^k ∣
      (originalCompatibleLocalMatrix p hp hp5 c v).val a b -
        (((c.val i).val.val a b).val : v.val.adicCompletionIntegers ℚ) := by
  letI : NeZero i.val.val := ⟨by have := i.val.two_le; omega⟩
  have hm := (originalCompatibleLocalMatrix_spec p hp hp5 c v k).trans
    (originalCompatiblePrimePowerMatrix_arbitrary_level p hp hp5 c v k i hik)
  have he := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2)
    (ZMod ((Rat.HeightOneSpectrum.primesEquiv v.val).val^k)) => M.val a b) hm
  change PadicInt.toZModPow k (rationalAwayLocalPadicEquiv p v
      ((originalCompatibleLocalMatrix p hp hp5 c v).val a b)) =
    ZMod.castHom hik (ZMod ((Rat.HeightOneSpectrum.primesEquiv v.val).val^k))
      ((c.val i).val.val a b) at he
  have hc : ((((c.val i).val.val a b).val : ℕ) :
      ZMod ((Rat.HeightOneSpectrum.primesEquiv v.val).val^k)) =
    ZMod.castHom hik (ZMod ((Rat.HeightOneSpectrum.primesEquiv v.val).val^k))
      ((c.val i).val.val a b) := by
    rw [ZMod.natCast_val,ZMod.castHom_apply]
  exact padicResidue_natCast_sub_dvd (rationalAwayLocalPadicEquiv p v) k _ _ (he.trans hc.symm)

end VasiuICM
#print axioms VasiuICM.originalCompatibleLocalMatrix_entry_sub_dvd
