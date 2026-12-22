import RequestProject.Crystalline.AnthropicRelativeGroupLawBridge
import RequestProject.Vasiu.StandardModularUniversalAbelianScheme

/-!
# Actual inputs for the donor multiplication-isogeny theorem

The universal curve supplies every geometric/group-law input to the donor
finite-flat multiplication theorem. No input here asserts finite, flat,
quasi-finite, or isogeny properties of multiplication.

The remaining port for the full isogeny statement is the donor flatness proof.
Over a Noetherian base ring its Noetherian hypothesis holds for the actual coordinate algebra.
The unit hypothesis can be supplied either in that coordinate algebra or by
mapping a unit of the original base ring.
-/

noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve

open AlgebraicGeometry CategoryTheory Limits
open StandardModularIntegralLevelThree

variable (R : Type) [CommRing R]

/-- The donor's point-functor group law on the unchanged universal curve. -/
def universalAnthropicRelativeGroupLaw :
    GoodReductionJacobian.RelativeGroupLaw (CoordinateRing R)
      (universalAbelianScheme R).hom :=
  (universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw

theorem universalAnthropicRelativeGroupLaw_commutative :
    (universalAnthropicRelativeGroupLaw R).IsCommutative :=
  (universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw_commutative

/-- The donor's weaker, topological connected-fibre condition follows from the
already proved geometric integrality of the original projective cubic. -/
theorem universalAbelianScheme_connected_topologicalFibres
    (s : Spec (CommRingCat.of (CoordinateRing R))) :
    _root_.IsConnected ((universalAbelianScheme R).hom.base ⁻¹' {s}) := by
  let f := (universalAbelianScheme R).hom
  letI : GeometricallyIntegral f :=
    WeierstrassCubic.structureMorphism_geometricallyIntegral (universalCurve R)
  letI : ConnectedSpace (f.fiber s) := IrreducibleSpace.connectedSpace _
  change _root_.IsConnected (f ⁻¹' {s})
  rw [← f.range_fiberι s]
  exact isConnected_range (f.fiberι s).continuous

/-- Every property in the donor's abelian-scheme bundle is produced on the
actual universal curve. -/
theorem universalAnthropicAbelianSchemePropertyBundle :
    GoodReductionJacobian.AbelianSchemePropertyBundle (CoordinateRing R)
      (universalAbelianScheme R).hom where
  smooth := (universalAbelianScheme R).smooth_hom
  proper := (universalAbelianScheme R).isProper_hom
  connectedFibres := universalAbelianScheme_connected_topologicalFibres R
  hasGroupLaw := ⟨universalAnthropicRelativeGroupLaw R⟩

/-- The donor multiplier is the existing intrinsic multiplication morphism. -/
theorem universalAnthropicRelativeGroupLaw_schemeNsmul (n : ℕ) :
    (universalAnthropicRelativeGroupLaw R).schemeNsmul n =
      (universalAbelianScheme R).toCommGroupSchemeOver.mulByN n :=
  (universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw_schemeNsmul n

/-- Polynomial rings in two variables, their quotients, and their localizations
preserve the Noetherian hypothesis needed by the donor flatness argument. -/
theorem coordinateRing_isNoetherian [IsNoetherianRing R] :
    IsNoetherianRing (CoordinateRing R) := by
  infer_instance

/-- Invertibility in the base ring implies invertibility on the actual modular
coordinate algebra. This includes every positive prime over the rational base. -/
theorem coordinateRing_natCast_isUnit (n : ℕ) (hn : IsUnit (n : R)) :
    IsUnit (n : CoordinateRing R) := by
  simpa only [map_natCast] using! hn.map (algebraMap R (CoordinateRing R))

end VasiuICM.StandardModularUniversalProjectiveCurve

