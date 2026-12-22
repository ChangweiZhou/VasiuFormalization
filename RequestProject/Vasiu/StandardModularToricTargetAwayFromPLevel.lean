import RequestProject.Vasiu.StandardModularGL2AwayFromPLevel
import RequestProject.Vasiu.ModularCurveToricTarget

/-!
# The integral `(GL_2 x G_m)(A_f^p)` level

The `GL_2` factor uses matrix and inverse-matrix entries integral away from
`p`; the `G_m` factor requires its coordinate and inverse coordinate to be
integral at the same places.  Their pullbacks along the two represented
projections define the target subgroup.  Openness and compatibility with the
cover projection are proved in the evaluation topology.
-/

namespace VasiuICM

variable {p : ℕ} {hp : p.Prime}

noncomputable abbrev MultiplicativeAwayFromPGroup :=
  AffineGroupHopf.multiplicativeGroup ℚ

/-- An adelic unit is integral when it and its inverse are integral at every
finite place. -/
def multiplicativeAwayFromPIntegral
    (g : MultiplicativeAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) : Prop :=
  g (LaurentPolynomial.T 1) ∈ rationalAwayFromPIntegralSet p hp ∧
    g (LaurentPolynomial.T (-1)) ∈ rationalAwayFromPIntegralSet p hp

theorem multiplicativeAwayFromPIntegral_one :
    multiplicativeAwayFromPIntegral
      (1 : MultiplicativeAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) := by
  constructor
  · rw [AffineGroupHopf.Points.one_apply]
    erw [LaurentPolynomial.counit_T]
    exact RationalAwayFromPIntegralSet.one_mem
  · rw [AffineGroupHopf.Points.one_apply]
    erw [LaurentPolynomial.counit_T]
    exact RationalAwayFromPIntegralSet.one_mem

theorem multiplicativeAwayFromPIntegral_mul
    {g h : MultiplicativeAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)}
    (hg : multiplicativeAwayFromPIntegral g)
    (hh : multiplicativeAwayFromPIntegral h) :
    multiplicativeAwayFromPIntegral (g * h) := by
  constructor
  · rw [AffineGroupHopf.Points.mul_apply]
    erw [LaurentPolynomial.comul_T]
    simpa using! RationalAwayFromPIntegralSet.mul_mem hg.1 hh.1
  · rw [AffineGroupHopf.Points.mul_apply]
    erw [LaurentPolynomial.comul_T]
    simpa using! RationalAwayFromPIntegralSet.mul_mem hg.2 hh.2

theorem multiplicativeAwayFromPIntegral_inv
    {g : MultiplicativeAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)}
    (hg : multiplicativeAwayFromPIntegral g) :
    multiplicativeAwayFromPIntegral g⁻¹ := by
  constructor
  · rw [AffineGroupHopf.Points.inv_apply]
    erw [LaurentPolynomial.antipode_T]
    simpa using! hg.2
  · rw [AffineGroupHopf.Points.inv_apply]
    erw [LaurentPolynomial.antipode_T]
    simpa using! hg.1

/-- The integral finite-adelic unit subgroup of `G_m(A_f)`. -/
noncomputable def multiplicativeAwayFromPIntegralSubgroup :
    Subgroup (MultiplicativeAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) where
  carrier := {g | multiplicativeAwayFromPIntegral g}
  one_mem' := multiplicativeAwayFromPIntegral_one
  mul_mem' := fun hg hh => multiplicativeAwayFromPIntegral_mul hg hh
  inv_mem' := fun hg => multiplicativeAwayFromPIntegral_inv hg

noncomputable abbrev multiplicativeAwayFromPPointTopology :
    TopologicalSpace
      (MultiplicativeAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  AffineGroupHopf.Points.evaluationTopology
    MultiplicativeAwayFromPGroup (RationalAwayFromPAdeleRing p hp)

theorem multiplicativeAwayFromPIntegralSubgroup_isOpen :
    @IsOpen
      (MultiplicativeAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))
      multiplicativeAwayFromPPointTopology
      (multiplicativeAwayFromPIntegralSubgroup (p := p) (hp := hp) :
        Set (MultiplicativeAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))) := by
  letI : TopologicalSpace
      (MultiplicativeAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
    multiplicativeAwayFromPPointTopology
  change IsOpen {g | multiplicativeAwayFromPIntegral g}
  rw [show {g : MultiplicativeAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp) |
      multiplicativeAwayFromPIntegral g} =
      {g | g (LaurentPolynomial.T 1) ∈ rationalAwayFromPIntegralSet p hp} ∩
        {g | g (LaurentPolynomial.T (-1)) ∈ rationalAwayFromPIntegralSet p hp} by
      ext g
      rfl]
  exact IsOpen.inter
    ((rationalAwayFromPIntegralSet_isOpen p hp).preimage
      (AffineGroupHopf.Points.evaluation_continuous
        MultiplicativeAwayFromPGroup (RationalAwayFromPAdeleRing p hp)
        (LaurentPolynomial.T 1)))
    ((rationalAwayFromPIntegralSet_isOpen p hp).preimage
      (AffineGroupHopf.Points.evaluation_continuous
        MultiplicativeAwayFromPGroup (RationalAwayFromPAdeleRing p hp)
        (LaurentPolynomial.T (-1))))

/-- The target integral level is the intersection of the pullbacks of the
integral levels on its `GL_2` and `G_m` factors. -/
noncomputable def toricTargetAwayFromPIntegralSubgroup :
    Subgroup (ModularCurveToricTarget.group.Points (RationalAwayFromPAdeleRing p hp)) :=
  Subgroup.comap
      (AffineGroupHopf.Hom.pointsMap (A := (RationalAwayFromPAdeleRing p hp))
        ModularCurveToricTarget.toCover)
      (generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp)) ⊓
    Subgroup.comap
      (AffineGroupHopf.Hom.pointsMap (A := (RationalAwayFromPAdeleRing p hp))
        ModularCurveToricTarget.toTorus)
      multiplicativeAwayFromPIntegralSubgroup

noncomputable def toricTargetAwayFromPIntegralLevel :
    AwayFromPLevel p hp ModularCurveToricTarget.group :=
  ⟨toricTargetAwayFromPIntegralSubgroup⟩


noncomputable abbrev toricTargetAwayFromPPointTopology :
    TopologicalSpace
      (ModularCurveToricTarget.group.Points (RationalAwayFromPAdeleRing p hp)) :=
  AffineGroupHopf.Points.evaluationTopology
    ModularCurveToricTarget.group (RationalAwayFromPAdeleRing p hp)

theorem toricTargetAwayFromPIntegralLevel_isOpen :
    @IsOpen
      (ModularCurveToricTarget.group.Points (RationalAwayFromPAdeleRing p hp))
      toricTargetAwayFromPPointTopology
      ((toricTargetAwayFromPIntegralLevel (p := p) (hp := hp)).subgroup :
        Set (ModularCurveToricTarget.group.Points (RationalAwayFromPAdeleRing p hp))) := by
  letI : TopologicalSpace
      (ModularCurveToricTarget.group.Points (RationalAwayFromPAdeleRing p hp)) :=
    toricTargetAwayFromPPointTopology
  letI : TopologicalSpace
      (ModularCurveShimura.rationalGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
    generalLinearTwoAwayFromPPointTopology (q := p) (hq := hp)
  letI : TopologicalSpace
      (MultiplicativeAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
    multiplicativeAwayFromPPointTopology
  change IsOpen
    ((AffineGroupHopf.Hom.pointsMap (A := (RationalAwayFromPAdeleRing p hp))
        ModularCurveToricTarget.toCover) ⁻¹'
        (generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp) :
          Set (ModularCurveShimura.rationalGroup.Points (RationalAwayFromPAdeleRing p hp))) ∩
      (AffineGroupHopf.Hom.pointsMap (A := (RationalAwayFromPAdeleRing p hp))
        ModularCurveToricTarget.toTorus) ⁻¹'
        (multiplicativeAwayFromPIntegralSubgroup (p := p) (hp := hp) :
          Set (MultiplicativeAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))))
  exact IsOpen.inter
    (generalLinearTwoAwayFromPIntegralLevel_isOpen.preimage
      (AffineGroupHopf.Hom.pointsMap_continuous_evaluationTopology
        ModularCurveToricTarget.toCover))
    (multiplicativeAwayFromPIntegralSubgroup_isOpen.preimage
      (AffineGroupHopf.Hom.pointsMap_continuous_evaluationTopology
        ModularCurveToricTarget.toTorus))

/-- The constructed target level maps to the constructed modular-cover level
under the first projection. -/
theorem toricTargetAwayFromPIntegralLevel_mapsTo_cover :
    (toricTargetAwayFromPIntegralLevel (p := p) (hp := hp)).MapsTo
      (standardModularCoverAwayFromPIntegralLevel p hp)
      ModularCurveToricTarget.toCover := by
  rintro y ⟨x, hx, rfl⟩
  exact hx.1
end VasiuICM
