import RequestProject.Vasiu.P3B0PositiveDimensionalBoundary
import RequestProject.Crystalline.AbelianIsogeny
import RequestProject.Open.AbelianCarrierNegativeWitnesses

/-!
# P3B-0 boundary regression

This checks that the positive-dimensional gate is indexed by an actual abelian
scheme and its intrinsic Lie module.  It does not manufacture a witness.
-/

namespace VasiuICM

open AlgebraicGeometry

universe u

theorem p3b0_witness_keeps_actual_nontrivial_lie
    {R : Type u} [CommRing R]
    (W : PositiveDimensionalAbelianSchemeWitness R) :
    Nontrivial W.lie :=
  W.exposes_nontrivial_intrinsic_lie

theorem p3b0_trivial_carrier_is_not_a_positive_lie_source
    {R : Type u} [CommRing R] :
    Subsingleton
      (Va3.Lie.LieTangent (CommRingCat.of R)
        (CommGroupSchemeOver.trivial
          (AlgebraicGeometry.Spec (CommRingCat.of R)))) :=
  PositiveDimensionalAbelianSchemeWitness.trivial_lie_tangent_subsingleton

theorem p3b0_actual_witness_and_isogeny_close_torsion_subgate
    {R : Type u} [CommRing R]
    (W : PositiveDimensionalAbelianSchemeWitness R) {p : ℕ}
    (hp : W.abelianScheme.IsogenyTheorem p) :
    AbelianSchemeTorsionFiniteFlatTheorem W.abelianScheme p :=
  W.abelianScheme.torsionFiniteFlat_of_isogeny hp

theorem p3b0_constant_order_two_carrier_is_proper_and_disconnected
    {S : AlgebraicGeometry.Scheme.{u}} [Nonempty S] :
    IsProper (VasiuICM.OpenAbelianCarrier.constantBoolCarrier_hom S) ∧
      ¬ ConnectedSpace
        (VasiuICM.OpenAbelianCarrier.constantBoolCarrier S : Type u) :=
  ⟨inferInstance,
    VasiuICM.OpenAbelianCarrier.constantBoolCarrier_not_connected_of_nonempty S⟩

end VasiuICM
