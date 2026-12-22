import RequestProject.Vasiu.OriginalArithmeticResidueSeparation
import RequestProject.Vasiu.OriginalCompatibleThreeKernelGroup

/-! Extract actual compatible q-power matrices from a coherent family at the
original arithmetic indices 3*q^k, retaining literal reduction maps. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

theorem originalAwaySeparationIndex_mono (v : RationalAwayFromPPlaces p)
    {k l : ℕ} (h : k ≤ l) :
    originalAwaySeparationIndex p hp hp5 v k ≤ originalAwaySeparationIndex p hp hp5 v l := by
  change 3*(Rat.HeightOneSpectrum.primesEquiv v.val).val^k ∣
    3*(Rat.HeightOneSpectrum.primesEquiv v.val).val^l
  obtain ⟨d,hd⟩ := pow_dvd_pow (Rat.HeightOneSpectrum.primesEquiv v.val).val h
  refine ⟨d,?_⟩
  rw [hd]
  ring

def originalCompatiblePrimePowerMatrix
    (c : OriginalCompatibleThreeKernelGroup ((basePrime p hp).localRing))
    (v : RationalAwayFromPPlaces p) (k : ℕ) :
    Matrix.GeneralLinearGroup (Fin 2) (ZMod ((Rat.HeightOneSpectrum.primesEquiv v.val).val^k)) :=
  Matrix.GeneralLinearGroup.map
    (ZMod.castHom (show (Rat.HeightOneSpectrum.primesEquiv v.val).val^k ∣
      (originalAwaySeparationIndex p hp hp5 v k).val.val from dvd_mul_left _ _)
      (ZMod ((Rat.HeightOneSpectrum.primesEquiv v.val).val^k)))
    (c.val (originalAwaySeparationIndex p hp hp5 v k)).val

theorem originalCompatiblePrimePowerMatrix_reduce
    (c : OriginalCompatibleThreeKernelGroup ((basePrime p hp).localRing))
    (v : RationalAwayFromPPlaces p) {k l : ℕ} (h : k ≤ l) :
    Matrix.GeneralLinearGroup.map
      (ZMod.castHom (pow_dvd_pow (Rat.HeightOneSpectrum.primesEquiv v.val).val h)
        (ZMod ((Rat.HeightOneSpectrum.primesEquiv v.val).val^k)))
      (originalCompatiblePrimePowerMatrix p hp hp5 c v l) =
      originalCompatiblePrimePowerMatrix p hp hp5 c v k := by
  have hc := congrArg Subtype.val
    (c.property (originalAwaySeparationIndex_mono p hp hp5 v h))
  change Matrix.GeneralLinearGroup.map
      (ZMod.castHom (originalAwaySeparationIndex_mono p hp hp5 v h)
        (ZMod (originalAwaySeparationIndex p hp hp5 v k).val.val))
      (c.val (originalAwaySeparationIndex p hp hp5 v l)).val =
      (c.val (originalAwaySeparationIndex p hp hp5 v k)).val at hc
  unfold originalCompatiblePrimePowerMatrix
  rw [← hc]
  simp only [← Matrix.GeneralLinearGroup.map_comp_apply,
    ← Matrix.GeneralLinearGroup.map_comp,ZMod.castHom_comp]

end VasiuICM
#print axioms VasiuICM.originalAwaySeparationIndex_mono
#print axioms VasiuICM.originalCompatiblePrimePowerMatrix_reduce
