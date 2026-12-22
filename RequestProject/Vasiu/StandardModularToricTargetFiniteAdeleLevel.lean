import RequestProject.Vasiu.StandardModularGL2FiniteAdeleLevel
import RequestProject.Vasiu.ModularCurveToricTarget
import RequestProject.Vasiu.StandardModularToricTargetAwayFromPLevel

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-!
# The integral `(GL_2 x G_m)(A_f)` level

This module constructs the full finite-adelic level of the distinct modular
target.  The `GL_2` factor uses integral matrix and inverse-matrix entries; the
`G_m` factor requires both the coordinate and its inverse to be integral finite
adeles.  Their pullbacks along the two represented projections define the
target subgroup.  Openness and compatibility with the cover projection are
proved from the evaluation topology.

Compactness is proved separately from closed inverse-pair realizations of the
integral `GL_2` and `G_m` factors.
-/

namespace VasiuICM

noncomputable abbrev MultiplicativeFiniteAdeleGroup :=
  AffineGroupHopf.multiplicativeGroup ℚ

/-- An adelic unit is integral when it and its inverse are integral at every
finite place. -/
def multiplicativeFiniteAdeleIntegral
    (g : MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing) : Prop :=
  g (LaurentPolynomial.T 1) ∈ rationalFiniteAdeleIntegralSet ∧
    g (LaurentPolynomial.T (-1)) ∈ rationalFiniteAdeleIntegralSet

theorem multiplicativeFiniteAdeleIntegral_one :
    multiplicativeFiniteAdeleIntegral
      (1 : MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing) := by
  constructor
  · rw [AffineGroupHopf.Points.one_apply]
    erw [LaurentPolynomial.counit_T]
    exact RationalFiniteAdeleIntegralSet.one_mem
  · rw [AffineGroupHopf.Points.one_apply]
    erw [LaurentPolynomial.counit_T]
    exact RationalFiniteAdeleIntegralSet.one_mem

theorem multiplicativeFiniteAdeleIntegral_mul
    {g h : MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing}
    (hg : multiplicativeFiniteAdeleIntegral g)
    (hh : multiplicativeFiniteAdeleIntegral h) :
    multiplicativeFiniteAdeleIntegral (g * h) := by
  constructor
  · rw [AffineGroupHopf.Points.mul_apply]
    erw [LaurentPolynomial.comul_T]
    simpa using! RationalFiniteAdeleIntegralSet.mul_mem hg.1 hh.1
  · rw [AffineGroupHopf.Points.mul_apply]
    erw [LaurentPolynomial.comul_T]
    simpa using! RationalFiniteAdeleIntegralSet.mul_mem hg.2 hh.2

theorem multiplicativeFiniteAdeleIntegral_inv
    {g : MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing}
    (hg : multiplicativeFiniteAdeleIntegral g) :
    multiplicativeFiniteAdeleIntegral g⁻¹ := by
  constructor
  · rw [AffineGroupHopf.Points.inv_apply]
    erw [LaurentPolynomial.antipode_T]
    simpa using! hg.2
  · rw [AffineGroupHopf.Points.inv_apply]
    erw [LaurentPolynomial.antipode_T]
    simpa using! hg.1

/-- The integral finite-adelic unit subgroup of `G_m(A_f)`. -/
noncomputable def multiplicativeFiniteAdeleIntegralSubgroup :
    Subgroup (MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing) where
  carrier := {g | multiplicativeFiniteAdeleIntegral g}
  one_mem' := multiplicativeFiniteAdeleIntegral_one
  mul_mem' := fun hg hh => multiplicativeFiniteAdeleIntegral_mul hg hh
  inv_mem' := fun hg => multiplicativeFiniteAdeleIntegral_inv hg

noncomputable abbrev multiplicativeFiniteAdelePointTopology :
    TopologicalSpace
      (MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing) :=
  AffineGroupHopf.Points.evaluationTopology
    MultiplicativeFiniteAdeleGroup RationalFiniteAdeleRing

theorem multiplicativeFiniteAdeleIntegralSubgroup_isOpen :
    @IsOpen
      (MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing)
      multiplicativeFiniteAdelePointTopology
      (multiplicativeFiniteAdeleIntegralSubgroup :
        Set (MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing)) := by
  letI : TopologicalSpace
      (MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing) :=
    multiplicativeFiniteAdelePointTopology
  change IsOpen {g | multiplicativeFiniteAdeleIntegral g}
  rw [show {g : MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing |
      multiplicativeFiniteAdeleIntegral g} =
      {g | g (LaurentPolynomial.T 1) ∈ rationalFiniteAdeleIntegralSet} ∩
        {g | g (LaurentPolynomial.T (-1)) ∈ rationalFiniteAdeleIntegralSet} by
      ext g
      rfl]
  exact IsOpen.inter
    (rationalFiniteAdeleIntegralSet_isOpen.preimage
      (AffineGroupHopf.Points.evaluation_continuous
        MultiplicativeFiniteAdeleGroup RationalFiniteAdeleRing
        (LaurentPolynomial.T 1)))
    (rationalFiniteAdeleIntegralSet_isOpen.preimage
      (AffineGroupHopf.Points.evaluation_continuous
        MultiplicativeFiniteAdeleGroup RationalFiniteAdeleRing
        (LaurentPolynomial.T (-1))))

/-- The target integral level is the intersection of the pullbacks of the
integral levels on its `GL_2` and `G_m` factors. -/
noncomputable def toricTargetFiniteAdeleIntegralSubgroup :
    Subgroup (ModularCurveToricTarget.group.Points RationalFiniteAdeleRing) :=
  Subgroup.comap
      (AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing)
        ModularCurveToricTarget.toCover)
      generalLinearTwoFiniteAdeleIntegralLevel ⊓
    Subgroup.comap
      (AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing)
        ModularCurveToricTarget.toTorus)
      multiplicativeFiniteAdeleIntegralSubgroup

noncomputable def toricTargetFiniteAdelicLevel :
    FiniteAdelicLevel ModularCurveToricTarget.group :=
  ⟨toricTargetFiniteAdeleIntegralSubgroup⟩

/-- The fixed modular-cover finite-adelic level, packaged in the shared
production carrier. -/
noncomputable def standardModularCoverFiniteAdelicLevel :
    FiniteAdelicLevel ModularCurveShimura.rationalGroup :=
  ⟨generalLinearTwoFiniteAdeleIntegralLevel⟩

noncomputable abbrev toricTargetFiniteAdelePointTopology :
    TopologicalSpace
      (ModularCurveToricTarget.group.Points RationalFiniteAdeleRing) :=
  AffineGroupHopf.Points.evaluationTopology
    ModularCurveToricTarget.group RationalFiniteAdeleRing

theorem toricTargetFiniteAdelicLevel_isOpen :
    @IsOpen
      (ModularCurveToricTarget.group.Points RationalFiniteAdeleRing)
      toricTargetFiniteAdelePointTopology
      (toricTargetFiniteAdelicLevel.subgroup :
        Set (ModularCurveToricTarget.group.Points RationalFiniteAdeleRing)) := by
  letI : TopologicalSpace
      (ModularCurveToricTarget.group.Points RationalFiniteAdeleRing) :=
    toricTargetFiniteAdelePointTopology
  letI : TopologicalSpace
      (ModularCurveShimura.rationalGroup.Points RationalFiniteAdeleRing) :=
    generalLinearTwoFiniteAdelePointTopology
  letI : TopologicalSpace
      (MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing) :=
    multiplicativeFiniteAdelePointTopology
  change IsOpen
    ((AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing)
        ModularCurveToricTarget.toCover) ⁻¹'
        (generalLinearTwoFiniteAdeleIntegralLevel :
          Set (ModularCurveShimura.rationalGroup.Points RationalFiniteAdeleRing)) ∩
      (AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing)
        ModularCurveToricTarget.toTorus) ⁻¹'
        (multiplicativeFiniteAdeleIntegralSubgroup :
          Set (MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing)))
  exact IsOpen.inter
    (generalLinearTwoFiniteAdeleIntegralLevel_isOpen.preimage
      (AffineGroupHopf.Hom.pointsMap_continuous_evaluationTopology
        ModularCurveToricTarget.toCover))
    (multiplicativeFiniteAdeleIntegralSubgroup_isOpen.preimage
      (AffineGroupHopf.Hom.pointsMap_continuous_evaluationTopology
        ModularCurveToricTarget.toTorus))

/-- The constructed target level maps to the constructed modular-cover level
under the first projection. -/
theorem toricTargetFiniteAdelicLevel_mapsTo_cover :
    toricTargetFiniteAdelicLevel.MapsTo
      standardModularCoverFiniteAdelicLevel
      ModularCurveToricTarget.toCover := by
  rintro y ⟨x, hx, rfl⟩
  exact hx.1

/-- The direct integral cover level at finite places away from `p`. -/
noncomputable def standardModularCoverAwayFromPLevel
    (p : ℕ) (hp : p.Prime) :
    AwayFromPLevel p hp ModularCurveShimura.rationalGroup :=
  standardModularCoverAwayFromPIntegralLevel p hp

/-- The direct integral target level at finite places away from `p`. -/
noncomputable def toricTargetAwayFromPLevel
    (p : ℕ) (hp : p.Prime) :
    AwayFromPLevel p hp ModularCurveToricTarget.group :=
  toricTargetAwayFromPIntegralLevel (p := p) (hp := hp)

/-- The direct integral target level maps into the direct integral cover level. -/
theorem toricTargetAwayFromPLevel_mapsTo_cover
    (p : ℕ) (hp : p.Prime) :
    (toricTargetAwayFromPLevel p hp).MapsTo
      (standardModularCoverAwayFromPLevel p hp)
      ModularCurveToricTarget.toCover := by
  simpa [toricTargetAwayFromPLevel, standardModularCoverAwayFromPLevel] using!
    toricTargetAwayFromPIntegralLevel_mapsTo_cover
      (p := p) (hp := hp)

end VasiuICM
