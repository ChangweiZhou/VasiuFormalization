import RequestProject.Vasiu.StandardModularDeckInvolution
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange

/-!
# The marked-curve meaning of the explicit deck substitution

The coordinate substitution `B ↦ B + C, C ↦ -C` exchanges the two universal
level sections. The admissible Weierstrass change of variables is exactly
`(u,r,s,t) = (-1,C,1,B+C)`. This proves the concrete marked-curve identity
needed before assigning the residual quotient to an adelic level.

Va3 §3.4.5 supplies the finite-quotient framework. The formulas here concern
the repository's explicit level-three presentation, not a formula stated in
Va3. Under the existing column-vector convention, exchanging the markings
corresponds to the swap matrix, not the legacy matrix `[[1,1],[0,-1]]`.
This file does not assert an adelic or canonical-model identification.
-/

noncomputable section
namespace VasiuICM.StandardModularDeckMarkedSwap

open WeierstrassCurve StandardModularFineLevelThreeScheme StandardModularDeckInvolution

local instance : Module AffineRing AffineRing := Semiring.toModule
local instance : DistribMulAction AffineRing AffineRing :=
  (Semiring.toModule (R := AffineRing)).toDistribMulAction

/-- The actual change of Weierstrass coordinates that exchanges the markings. -/
def markedSwapVariableChange : VariableChange CoordinateRing :=
  ⟨-1, c, 1, b + c⟩

/-- Pulling the universal curve back by the explicit involution is precisely
the curve obtained by exchanging its two normalized level sections. -/
theorem markedSwapVariableChange_curve :
    markedSwapVariableChange • universalCurve = universalCurve.map sigmaRingHom := by
  ext <;>
    simp only [markedSwapVariableChange, universalCurve, variableChange_a₁,
      variableChange_a₂, variableChange_a₃, variableChange_a₄, variableChange_a₆,
      WeierstrassCurve.map, a1_formula, a3_formula, map_sub, map_mul, map_pow,
      map_neg, map_ofNat, map_one, map_zero, sigmaRingHom_b,
      sigmaRingHom_c, inv_neg, inv_one, Units.val_neg, Units.val_one]
  all_goals first | (solve | ring) | linear_combination c * coordinate_conic

/-- The old first marked section becomes the second marked section of the
involuted curve, with coordinates `(σ(C), σ(B+C)) = (-C,B)`. -/
theorem markedSwapVariableChange_first :
    ((markedSwapVariableChange.u⁻¹ : CoordinateRingˣ) : CoordinateRing) ^ 2 *
        (0 - markedSwapVariableChange.r) = sigmaRingHom c ∧
      ((markedSwapVariableChange.u⁻¹ : CoordinateRingˣ) : CoordinateRing) ^ 3 *
        (0 - markedSwapVariableChange.s * (0 - markedSwapVariableChange.r) -
          markedSwapVariableChange.t) = sigmaRingHom (b + c) := by
  simp [markedSwapVariableChange] <;> ring

/-- The old second marked section becomes the first marked section `(0,0)`. -/
theorem markedSwapVariableChange_second :
    ((markedSwapVariableChange.u⁻¹ : CoordinateRingˣ) : CoordinateRing) ^ 2 *
        (c - markedSwapVariableChange.r) = 0 ∧
      ((markedSwapVariableChange.u⁻¹ : CoordinateRingˣ) : CoordinateRing) ^ 3 *
        (b + c - markedSwapVariableChange.s * (c - markedSwapVariableChange.r) -
          markedSwapVariableChange.t) = 0 := by
  simp [markedSwapVariableChange]

end VasiuICM.StandardModularDeckMarkedSwap

#print axioms VasiuICM.StandardModularDeckMarkedSwap.markedSwapVariableChange_curve
#print axioms VasiuICM.StandardModularDeckMarkedSwap.markedSwapVariableChange_first
#print axioms VasiuICM.StandardModularDeckMarkedSwap.markedSwapVariableChange_second
