import RequestProject.Vasiu.StandardModularFieldClassifierUniqueness
import RequestProject.Vasiu.StandardModularDeckMarkedSwap

/-!
# Swapping the actual marked generators in the field classifier

If two coordinate-ring maps classify the same Weierstrass curve with opposite
orders of its two marked sections, they differ by the explicit involution
`B ↦ B+C, C ↦ -C`. The proof combines the actual universal marked-curve swap
with the existing normalization uniqueness theorem. No desired equivariance
equality or choice of quotient carrier is an input.

The residual period classifier can consume this statement using its proved
normalization specification. That period consumer and the ensuing adelic
level assignment remain separate verification steps.
-/

noncomputable section
namespace VasiuICM.StandardModularPeriodUniformization

open WeierstrassCurve StandardModularFineLevelThreeScheme
open StandardModularDeckInvolution StandardModularDeckMarkedSwap

local instance : Module AffineRing AffineRing := Semiring.toModule
local instance : DistribMulAction AffineRing AffineRing :=
  (Semiring.toModule (R := AffineRing)).toDistribMulAction

/-- Specialize the actual universal change of marked coordinates. -/
def specializedMarkedSwap (phi : CoordinateRing →ₐ[ℚ] ℂ) : VariableChange ℂ :=
  markedSwapVariableChange.map phi.toRingHom

/-- The specialized curve is the fibre at the actual composite ring map. -/
theorem specializedMarkedSwap_curve (phi : CoordinateRing →ₐ[ℚ] ℂ) :
    specializedMarkedSwap phi • fibreCurve phi = fibreCurve (phi.comp sigmaAlg).toRingHom := by
  change (markedSwapVariableChange.map phi.toRingHom) •
    universalCurve.map phi.toRingHom = _
  rw [map_variableChange, markedSwapVariableChange_curve]
  rfl

/-- The old second section specializes to the new first section. -/
theorem specializedMarkedSwap_second (phi : CoordinateRing →ₐ[ℚ] ℂ) :
    variableChangeX (specializedMarkedSwap phi) (phi c) = 0 ∧
      variableChangeY (specializedMarkedSwap phi) (phi c) (phi (b + c)) = 0 := by
  simp [specializedMarkedSwap, markedSwapVariableChange, variableChangeX,
    variableChangeY, VariableChange.map]

/-- The old first section specializes to the new second section. -/
theorem specializedMarkedSwap_first (phi : CoordinateRing →ₐ[ℚ] ℂ) :
    variableChangeX (specializedMarkedSwap phi) 0 = (phi.comp sigmaAlg) c ∧
      variableChangeY (specializedMarkedSwap phi) 0 0 =
        (phi.comp sigmaAlg) (b + c) := by
  simp [specializedMarkedSwap, markedSwapVariableChange, variableChangeX,
    variableChangeY, VariableChange.map, AlgHom.comp_apply]
  ring

/-- Reversing the actual pair of normalized marked sections composes the
classifying map with the explicit deck involution. -/
theorem classifyingMap_swap (phi psi : CoordinateRing →ₐ[ℚ] ℂ)
    {W : WeierstrassCurve ℂ} {x0 y0 x1 y1 : ℂ} {V V' : VariableChange ℂ}
    (hV : V • W = fibreCurve phi)
    (h0x : variableChangeX V x0 = 0) (h0y : variableChangeY V x0 y0 = 0)
    (h1x : variableChangeX V x1 = phi c) (h1y : variableChangeY V x1 y1 = phi (b+c))
    (hV' : V' • W = fibreCurve psi)
    (h1x' : variableChangeX V' x1 = 0) (h1y' : variableChangeY V' x1 y1 = 0)
    (h0x' : variableChangeX V' x0 = psi c)
    (h0y' : variableChangeY V' x0 y0 = psi (b+c)) :
    psi = phi.comp sigmaAlg := by
  apply classifyingMap_unique psi (phi.comp sigmaAlg) hV' h1x' h1y' h0x' h0y'
    (V' := specializedMarkedSwap phi * V)
  · rw [mul_smul, hV, specializedMarkedSwap_curve]
    exact congrArg (fun f : CoordinateRing →+* ℂ => fibreCurve f)
      (RingHom.ext fun _ => rfl)
  · rw [variableChangeX_mul, h1x]
    exact (specializedMarkedSwap_second phi).1
  · rw [variableChangeY_mul, h1x, h1y]
    exact (specializedMarkedSwap_second phi).2
  · rw [variableChangeX_mul, h0x]
    exact (specializedMarkedSwap_first phi).1
  · rw [variableChangeY_mul, h0x, h0y]
    exact (specializedMarkedSwap_first phi).2

end VasiuICM.StandardModularPeriodUniformization

#print axioms VasiuICM.StandardModularPeriodUniformization.specializedMarkedSwap_curve
#print axioms VasiuICM.StandardModularPeriodUniformization.classifyingMap_swap
