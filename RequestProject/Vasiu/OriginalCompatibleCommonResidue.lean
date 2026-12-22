import RequestProject.Vasiu.OriginalCompatiblePrimePowerMatrices

/-! Coherent original finite matrices give the SAME residue at every common
divisor, using an actual common ORIGINAL level, not a presumed restricted-index cofinality. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve

theorem originalCompatible_common_residue (R : Type) [CommRing R]
    (c : OriginalCompatibleThreeKernelGroup R)
    (i j : ThreeDivisibleUnitDrinfeldLevel R) (d : ℕ)
    (hi : d ∣ i.val.val) (hj : d ∣ j.val.val) :
    Matrix.GeneralLinearGroup.map (ZMod.castHom hi (ZMod d)) (c.val i).val =
      Matrix.GeneralLinearGroup.map (ZMod.castHom hj (ZMod d)) (c.val j).val := by
  obtain ⟨k,hik,hjk⟩ := exists_ge_ge i j
  have hci := originalCompatibleThreeKernelEval_reduction R c hik
  have hcj := originalCompatibleThreeKernelEval_reduction R c hjk
  change Matrix.GeneralLinearGroup.map (ZMod.castHom hik (ZMod i.val.val))
    (c.val k).val = (c.val i).val at hci
  change Matrix.GeneralLinearGroup.map (ZMod.castHom hjk (ZMod j.val.val))
    (c.val k).val = (c.val j).val at hcj
  rw [← hci,← hcj]
  simp only [← Matrix.GeneralLinearGroup.map_comp_apply,
    ← Matrix.GeneralLinearGroup.map_comp,ZMod.castHom_comp]

theorem originalCompatiblePrimePowerMatrix_arbitrary_level (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (c : OriginalCompatibleThreeKernelGroup ((basePrime p hp).localRing))
    (v : RationalAwayFromPPlaces p) (k : ℕ)
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))
    (hi : (Rat.HeightOneSpectrum.primesEquiv v.val).val^k ∣ i.val.val) :
    originalCompatiblePrimePowerMatrix p hp hp5 c v k =
      Matrix.GeneralLinearGroup.map (ZMod.castHom hi
        (ZMod ((Rat.HeightOneSpectrum.primesEquiv v.val).val^k))) (c.val i).val :=
  originalCompatible_common_residue ((basePrime p hp).localRing) c
    (originalAwaySeparationIndex p hp hp5 v k) i _ (dvd_mul_left _ _) hi

end VasiuICM
#print axioms VasiuICM.originalCompatible_common_residue
#print axioms VasiuICM.originalCompatiblePrimePowerMatrix_arbitrary_level
