import RequestProject.External.FLT.PeriodPairUniformization

/-!
# Uniformization of the represented modular period curve

The period pair attached to a represented modular Hodge point has nonzero
lattice discriminant.  The copied FLT period-pair theorem can therefore be
applied to that exact object: the Weierstrass map is additive and surjective,
and its kernel is precisely the represented period lattice.

The main endpoint packages those three facts as an additive equivalence

`C / periodLattice J ~= (model J).toAffine.Point`.

This is an additive point-group uniformization of the represented period model,
not an analytic-space isomorphism or a marked family-level comparison;
it does not choose an elliptic curve or store a uniformization assertion in a
source-data field.
-/

namespace VasiuICM
namespace StandardModularPeriodUniformization

open ModularCurveShimura
open StandardModularEllipticLattice
open StandardModularPeriodWeierstrass

noncomputable section

/-- The represented period pair has nonzero lattice discriminant. -/
theorem periodPair_discriminantNeZero (J : HodgeDomain) :
    (periodPair J).DiscriminantNeZero :=
  PeriodPair.discriminant_ne_zero (periodPair J)

/-- The period-pair curve used by the uniformization theorem is definitionally
Vasiu's represented Weierstrass model. -/
theorem periodPair_weierstrassCurveFLT_eq_model (J : HodgeDomain) :
    (periodPair J).weierstrassCurveFLT = model J :=
  rfl

/-- The represented Weierstrass map, as an additive homomorphism. -/
noncomputable def uniformizationAddHom (J : HodgeDomain) :
    ℂ →+ (model J).toAffine.Point where
  toFun := (periodPair J).toPoint (periodPair_discriminantNeZero J)
  map_zero' := (periodPair J).toPoint_zero (periodPair_discriminantNeZero J)
  map_add' z w :=
    (PeriodPair.isUniformization_toPoint
      (periodPair J) (periodPair_discriminantNeZero J)).1 z w

/-- Every point of the represented Weierstrass curve is reached by the
Weierstrass map. -/
theorem uniformizationAddHom_surjective (J : HodgeDomain) :
    Function.Surjective (uniformizationAddHom J) :=
  (PeriodPair.isUniformization_toPoint
    (periodPair J) (periodPair_discriminantNeZero J)).2.1

/-- The exact kernel statement for the represented Weierstrass map. -/
theorem uniformizationAddHom_eq_zero_iff (J : HodgeDomain) (z : ℂ) :
    uniformizationAddHom J z = 0 ↔ z ∈ (periodPair J).lattice := by
  constructor
  · exact (PeriodPair.isUniformization_toPoint
      (periodPair J) (periodPair_discriminantNeZero J)).2.2 z
  · exact (periodPair J).toPoint_of_mem (periodPair_discriminantNeZero J)

theorem uniformizationAddHom_ker (J : HodgeDomain) :
    (uniformizationAddHom J).ker = (periodPair J).lattice.toAddSubgroup := by
  ext z
  rw [AddMonoidHom.mem_ker]
  exact uniformizationAddHom_eq_zero_iff J z

/-- The descended map from the represented complex period torus to the
represented elliptic curve. -/
noncomputable def torusToCurveAddHom (J : HodgeDomain) :
    ℂ ⧸ (periodPair J).lattice.toAddSubgroup →+ (model J).toAffine.Point :=
  QuotientAddGroup.lift (periodPair J).lattice.toAddSubgroup
    (uniformizationAddHom J) (by
      rw [← uniformizationAddHom_ker J])

theorem torusToCurveAddHom_surjective (J : HodgeDomain) :
    Function.Surjective (torusToCurveAddHom J) := by
  intro P
  obtain ⟨z, hz⟩ := uniformizationAddHom_surjective J P
  exact ⟨QuotientAddGroup.mk z, by
    rw [torusToCurveAddHom, QuotientAddGroup.lift_mk, hz]⟩

theorem torusToCurveAddHom_injective (J : HodgeDomain) :
    Function.Injective (torusToCurveAddHom J) := by
  intro x y
  induction x using QuotientAddGroup.induction_on with
  | _ x =>
    induction y using QuotientAddGroup.induction_on with
    | _ y =>
      intro h
      rw [torusToCurveAddHom, QuotientAddGroup.lift_mk,
        QuotientAddGroup.lift_mk] at h
      rw [QuotientAddGroup.eq_iff_sub_mem, ← uniformizationAddHom_ker J,
        AddMonoidHom.mem_ker]
      rw [map_sub, h, sub_self]

/-- The represented complex period torus is additively equivalent to the
affine point group of its nonsingular Weierstrass model. -/
noncomputable def torusAddEquivCurve (J : HodgeDomain) :
    ℂ ⧸ (periodPair J).lattice.toAddSubgroup ≃+
      (model J).toAffine.Point :=
  AddEquiv.ofBijective (torusToCurveAddHom J)
    ⟨torusToCurveAddHom_injective J, torusToCurveAddHom_surjective J⟩

end


end StandardModularPeriodUniformization
end VasiuICM
