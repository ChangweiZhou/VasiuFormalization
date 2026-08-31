import RequestProject.Vasiu.StandardModularPGL2FppfSurjective
import RequestProject.Vasiu.StandardModularGL2GeometricReductivity

/-!
# Connected geometric fibres of the represented integral PGL₂

The completed two-chart theorem makes the exact represented quotient
`GL₂ → PGL₂` fppf-surjective over `ℤ_(p)`.  After arbitrary field base
change its coordinate map is therefore faithfully flat, hence the induced map
on prime spectra is surjective.  Since the source fibre is the connected
represented `GL₂`, every field-valued fibre of the actual integral `PGL₂`
model is connected.

This is one geometric-group-scheme prerequisite for genuine reductivity.  It
does not use or conclude any legacy weighted-root-generation predicate.
-/

namespace VasiuICM
namespace GL2AdjointIntegralModel

open GL2AdjointBase

variable (p : ℕ) (hp : p.Prime)

local notation "O" => IntLocalizedAt p hp

noncomputable local instance connectedFibresIntegralGL2Hopf :
    HopfAlgebra O
      (GeneralLinearCoordinate.Coordinate (Fin 2) O) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) O

noncomputable local instance connectedFibresFieldGL2Hopf
    (K : Type) [Field K] :
    HopfAlgebra K
      (GeneralLinearCoordinate.Coordinate (Fin 2) K) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) K

/-- Every field base change of the actual integral adjoint image is connected.
The proof uses the actual base-changed fppf quotient, not a proxy model. -/
theorem integralPGL2_baseChange_isConnected
    (five_le_p : 5 ≤ p)
    (K : Type) [Field K] [Algebra O K] :
    ((integralPGL2 p hp).baseChange K).IsConnected := by
  let q := (integralAdjointQuotient p hp).baseChange K
  have hq : q.IsFppfSurjective :=
    (integralAdjointQuotient_isFppfSurjective p hp five_le_p).baseChange K
  let e := GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
    (Fin 2) O K
  letI : ConnectedSpace
      (PrimeSpectrum ((GL2AdjointBase.gl2 O).baseChange K).Coord) := by
    haveI : ConnectedSpace
        (PrimeSpectrum
          (GeneralLinearCoordinate.Coordinate (Fin 2) K)) :=
      StandardModularGL2GeometricReductivity.standardGL2_isConnected K
    exact
      (PrimeSpectrum.comapEquiv e.toAlgEquiv.toRingEquiv).symm.surjective.connectedSpace
        (PrimeSpectrum.continuous_comap e.toAlgEquiv.toRingEquiv.toRingHom)
  exact
    (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp hq.1).2.connectedSpace
      (PrimeSpectrum.continuous_comap q.coordRingHom)

/-- The exact represented integral `PGL₂` has connected geometric fibres
over every field-valued point of `ℤ_(p)`. -/
theorem integralPGL2_hasConnectedFibres (five_le_p : 5 ≤ p) :
    (integralPGL2 p hp).HasConnectedFibres := by
  intro K _ _
  exact integralPGL2_baseChange_isConnected p hp five_le_p K

end GL2AdjointIntegralModel
end VasiuICM
