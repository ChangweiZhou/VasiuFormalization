import RequestProject.Vasiu.OriginalCompatibleLocalEntryCongruence
import RequestProject.Vasiu.RationalLocalIntegerDivisibility
import RequestProject.Vasiu.RationalAwayIntegralResidueKernel

/-! Exact arbitrary-original-level residue of the reconstructed integral GL2
matrix. The proof uses native local primary divisibility and the actual CRT kernel. -/
-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

theorem originalCompatibleIntegralMatrix_entry_sub_dvd
    (c : OriginalCompatibleThreeKernelGroup ((basePrime p hp).localRing))
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing)) (a b : Fin 2) :
    (i.val.val : RationalAwayFromPIntegralProduct p) ∣
      (originalCompatibleIntegralMatrix p hp hp5 c).val a b -
        (((c.val i).val.val a b).val : RationalAwayFromPIntegralProduct p) := by
  have hN : i.val.val ≠ 0 := by have := i.val.two_le; omega
  have hl : ∀ v : RationalAwayFromPPlaces p,
      (i.val.val : v.val.adicCompletionIntegers ℚ) ∣
        (originalCompatibleIntegralMatrix p hp hp5 c).val a b v -
          (((c.val i).val.val a b).val : v.val.adicCompletionIntegers ℚ) := by
    intro v
    apply rationalLocal_nat_dvd_of_primary_dvd v.val i.val.val hN
    have he : (originalCompatibleIntegralMatrix p hp hp5 c).val a b v =
        (originalCompatibleLocalMatrix p hp hp5 c v).val a b :=
      congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) (v.val.adicCompletionIntegers ℚ) => M.val a b)
        (originalCompatibleIntegralMatrix_eval p hp hp5 c v)
    rw [he]
    exact originalCompatibleLocalMatrix_entry_sub_dvd p hp hp5 c v i _
      (((Rat.HeightOneSpectrum.primesEquiv v.val).property.pow_dvd_iff_le_factorization hN).mpr le_rfl) a b
  choose y hy using hl
  exact ⟨y,funext hy⟩

theorem originalCompatibleIntegralMatrix_residue
    (c : OriginalCompatibleThreeKernelGroup ((basePrime p hp).localRing))
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing)) :
    Matrix.GeneralLinearGroup.map
      (rationalAwayIntegralResidue p hp i.val.val (by have := i.val.two_le; omega)
        (originalArithmeticUnitDrinfeldLevel_coprime p hp hp5 i.val))
      (originalCompatibleIntegralMatrix p hp hp5 c) = (c.val i).val := by
  letI : NeZero i.val.val := ⟨by have := i.val.two_le; omega⟩
  apply Units.ext
  apply Matrix.ext
  intro a b
  have hz := (rationalAwayIntegralResidue_eq_zero_iff_dvd p hp i.val.val
    (by have := i.val.two_le; omega)
    (originalArithmeticUnitDrinfeldLevel_coprime p hp hp5 i.val) _).mpr
      (originalCompatibleIntegralMatrix_entry_sub_dvd p hp hp5 c i a b)
  rw [map_sub,map_natCast,ZMod.natCast_zmod_val,sub_eq_zero] at hz
  exact hz

end VasiuICM
#print axioms VasiuICM.originalCompatibleIntegralMatrix_entry_sub_dvd
#print axioms VasiuICM.originalCompatibleIntegralMatrix_residue
