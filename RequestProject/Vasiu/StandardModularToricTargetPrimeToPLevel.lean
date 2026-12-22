import RequestProject.Vasiu.StandardModularPrimeToPLevelTorsion
import RequestProject.Vasiu.StandardModularToricTargetFiniteAdeleCompactness
import RequestProject.Vasiu.StandardModularToricTargetAwayFromPCompactness

/-!
# Prime-to-p principal levels for the modular toric target
-/

namespace VasiuICM

variable {p : ℕ} {hp : p.Prime}

/-- Both unit coordinates are congruent to `1` modulo `N` away from `p`. -/
def multiplicativeAwayFromPPrincipalCongruent
    (p : ℕ) (hp : p.Prime) (N : ℕ)
    (g : MultiplicativeAwayFromPGroup.Points
      (RationalAwayFromPAdeleRing p hp)) : Prop :=
  awayFromPIntegralMultiple p hp N
      (g (LaurentPolynomial.T 1) - 1) ∧
    awayFromPIntegralMultiple p hp N
      (g (LaurentPolynomial.T (-1)) - 1)

theorem multiplicativeAwayFromPPrincipalCongruent_one
    (p : ℕ) (hp : p.Prime) (N : ℕ) :
    multiplicativeAwayFromPPrincipalCongruent p hp N
      (1 : MultiplicativeAwayFromPGroup.Points
        (RationalAwayFromPAdeleRing p hp)) := by
  constructor <;>
    rw [AffineGroupHopf.Points.one_apply] <;>
    erw [LaurentPolynomial.counit_T] <;>
    simpa using! AwayFromPIntegralMultiple.zero p hp N

theorem multiplicativeAwayFromPPrincipalCongruent_mul
    {p : ℕ} {hp : p.Prime} {N : ℕ}
    {g h : MultiplicativeAwayFromPGroup.Points
      (RationalAwayFromPAdeleRing p hp)}
    (hh_int : multiplicativeAwayFromPIntegral h)
    (hg : multiplicativeAwayFromPPrincipalCongruent p hp N g)
    (hh : multiplicativeAwayFromPPrincipalCongruent p hp N h) :
    multiplicativeAwayFromPPrincipalCongruent p hp N (g * h) := by
  constructor
  · rw [AffineGroupHopf.Points.mul_apply]
    erw [LaurentPolynomial.comul_T]
    change awayFromPIntegralMultiple p hp N
      (g (LaurentPolynomial.T 1) * h (LaurentPolynomial.T 1) - 1)
    have htotal := AwayFromPIntegralMultiple.add
      (AwayFromPIntegralMultiple.mul_right hg.1 hh_int.1) hh.1
    convert htotal using 1
    ring
  · rw [AffineGroupHopf.Points.mul_apply]
    erw [LaurentPolynomial.comul_T]
    change awayFromPIntegralMultiple p hp N
      (g (LaurentPolynomial.T (-1)) * h (LaurentPolynomial.T (-1)) - 1)
    have htotal := AwayFromPIntegralMultiple.add
      (AwayFromPIntegralMultiple.mul_right hg.2 hh_int.2) hh.2
    convert htotal using 1
    ring

theorem multiplicativeAwayFromPPrincipalCongruent_inv
    {p : ℕ} {hp : p.Prime} {N : ℕ}
    {g : MultiplicativeAwayFromPGroup.Points
      (RationalAwayFromPAdeleRing p hp)}
    (hg : multiplicativeAwayFromPPrincipalCongruent p hp N g) :
    multiplicativeAwayFromPPrincipalCongruent p hp N g⁻¹ := by
  constructor
  · rw [AffineGroupHopf.Points.inv_apply]
    erw [LaurentPolynomial.antipode_T]
    simpa using! hg.2
  · rw [AffineGroupHopf.Points.inv_apply]
    erw [LaurentPolynomial.antipode_T]
    simpa using! hg.1

noncomputable def multiplicativeAwayFromPPrincipalSubgroup
    (p : ℕ) (hp : p.Prime) (N : ℕ) :
    Subgroup (MultiplicativeAwayFromPGroup.Points
      (RationalAwayFromPAdeleRing p hp)) where
  carrier := {g | multiplicativeAwayFromPIntegral g ∧
    multiplicativeAwayFromPPrincipalCongruent p hp N g}
  one_mem' := ⟨multiplicativeAwayFromPIntegral_one,
    multiplicativeAwayFromPPrincipalCongruent_one p hp N⟩
  mul_mem' := fun hg hh => ⟨multiplicativeAwayFromPIntegral_mul hg.1 hh.1,
    multiplicativeAwayFromPPrincipalCongruent_mul hh.1 hg.2 hh.2⟩
  inv_mem' := fun hg => ⟨multiplicativeAwayFromPIntegral_inv hg.1,
    multiplicativeAwayFromPPrincipalCongruent_inv hg.2⟩

def multiplicativeAwayFromPPrincipalCongruenceLocus
    (p : ℕ) (hp : p.Prime) (N : ℕ) :
    Set (MultiplicativeAwayFromPGroup.Points
      (RationalAwayFromPAdeleRing p hp)) :=
  {g | multiplicativeAwayFromPPrincipalCongruent p hp N g}

theorem multiplicativeAwayFromPPrincipalSubgroup_coe
    (p : ℕ) (hp : p.Prime) (N : ℕ) :
    (multiplicativeAwayFromPPrincipalSubgroup p hp N :
      Set (MultiplicativeAwayFromPGroup.Points
        (RationalAwayFromPAdeleRing p hp))) =
      (multiplicativeAwayFromPIntegralSubgroup (p := p) (hp := hp) :
        Set (MultiplicativeAwayFromPGroup.Points
          (RationalAwayFromPAdeleRing p hp))) ∩
      multiplicativeAwayFromPPrincipalCongruenceLocus p hp N := by
  rfl

theorem multiplicativeAwayFromPPrincipalCongruenceLocus_isOpen
    (p : ℕ) (hp : p.Prime) (N : ℕ) (hN : N ≠ 0) :
    @IsOpen
      (MultiplicativeAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))
      (multiplicativeAwayFromPPointTopology (p := p) (hp := hp))
      (multiplicativeAwayFromPPrincipalCongruenceLocus p hp N) := by
  letI : TopologicalSpace
      (MultiplicativeAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
    multiplicativeAwayFromPPointTopology
  change IsOpen
    ({g : MultiplicativeAwayFromPGroup.Points
        (RationalAwayFromPAdeleRing p hp) |
      g (LaurentPolynomial.T 1) - 1 ∈
        awayFromPIntegralMultipleSet p hp N} ∩
      {g | g (LaurentPolynomial.T (-1)) - 1 ∈
        awayFromPIntegralMultipleSet p hp N})
  exact IsOpen.inter
    ((awayFromPIntegralMultipleSet_isOpen p hp N hN).preimage
      ((AffineGroupHopf.Points.evaluation_continuous
        MultiplicativeAwayFromPGroup (RationalAwayFromPAdeleRing p hp)
        (LaurentPolynomial.T 1)).sub continuous_const))
    ((awayFromPIntegralMultipleSet_isOpen p hp N hN).preimage
      ((AffineGroupHopf.Points.evaluation_continuous
        MultiplicativeAwayFromPGroup (RationalAwayFromPAdeleRing p hp)
        (LaurentPolynomial.T (-1))).sub continuous_const))

theorem multiplicativeAwayFromPPrincipalCongruenceLocus_isClosed
    (p : ℕ) (hp : p.Prime) (N : ℕ) (hN : N ≠ 0) :
    @IsClosed
      (MultiplicativeAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))
      (multiplicativeAwayFromPPointTopology (p := p) (hp := hp))
      (multiplicativeAwayFromPPrincipalCongruenceLocus p hp N) := by
  letI : TopologicalSpace
      (MultiplicativeAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
    multiplicativeAwayFromPPointTopology
  change IsClosed
    ({g : MultiplicativeAwayFromPGroup.Points
        (RationalAwayFromPAdeleRing p hp) |
      g (LaurentPolynomial.T 1) - 1 ∈
        awayFromPIntegralMultipleSet p hp N} ∩
      {g | g (LaurentPolynomial.T (-1)) - 1 ∈
        awayFromPIntegralMultipleSet p hp N})
  exact IsClosed.inter
    ((awayFromPIntegralMultipleSet_isClosed p hp N hN).preimage
      ((AffineGroupHopf.Points.evaluation_continuous
        MultiplicativeAwayFromPGroup (RationalAwayFromPAdeleRing p hp)
        (LaurentPolynomial.T 1)).sub continuous_const))
    ((awayFromPIntegralMultipleSet_isClosed p hp N hN).preimage
      ((AffineGroupHopf.Points.evaluation_continuous
        MultiplicativeAwayFromPGroup (RationalAwayFromPAdeleRing p hp)
        (LaurentPolynomial.T (-1))).sub continuous_const))

theorem multiplicativeAwayFromPPrincipalSubgroup_isCompactOpen
    (p : ℕ) (hp : p.Prime) (N : ℕ) (hN : N ≠ 0) :
    @IsCompact
        (MultiplicativeAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))
        (multiplicativeAwayFromPPointTopology (p := p) (hp := hp))
        (multiplicativeAwayFromPPrincipalSubgroup p hp N : Set _) ∧
      @IsOpen
        (MultiplicativeAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))
        (multiplicativeAwayFromPPointTopology (p := p) (hp := hp))
        (multiplicativeAwayFromPPrincipalSubgroup p hp N : Set _) := by
  letI : TopologicalSpace
      (MultiplicativeAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
    multiplicativeAwayFromPPointTopology
  rw [multiplicativeAwayFromPPrincipalSubgroup_coe]
  exact ⟨
    (multiplicativeAwayFromPIntegralSubgroup_isCompact
      (ell := p) (hell := hp)).inter_right
        (multiplicativeAwayFromPPrincipalCongruenceLocus_isClosed p hp N hN),
    multiplicativeAwayFromPIntegralSubgroup_isOpen.inter
      (multiplicativeAwayFromPPrincipalCongruenceLocus_isOpen p hp N hN)⟩

noncomputable def multiplicativeFiniteAdeleAwayRestrictionPointHom
    (p : ℕ) (hp : p.Prime) :
    MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing →*
      MultiplicativeAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp) :=
  AffineGroupHopf.Points.mapAlg MultiplicativeFiniteAdeleGroup
    (rationalFiniteAdeleAwayRestrictionAlgHom p hp)

theorem multiplicativeFiniteAdeleAwayRestrictionPointHom_continuous
    (p : ℕ) (hp : p.Prime) :
    @Continuous
      (MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing)
      (MultiplicativeAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))
      multiplicativeFiniteAdelePointTopology
      (multiplicativeAwayFromPPointTopology (p := p) (hp := hp))
      (multiplicativeFiniteAdeleAwayRestrictionPointHom p hp) := by
  letI : TopologicalSpace
      (MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing) :=
    multiplicativeFiniteAdelePointTopology
  letI : TopologicalSpace
      (MultiplicativeAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
    multiplicativeAwayFromPPointTopology
  rw [continuous_induced_rng]
  exact continuous_pi fun x =>
    (rationalFiniteAdeleAwayRestriction_continuous p hp).comp
      (AffineGroupHopf.Points.evaluation_continuous
        MultiplicativeFiniteAdeleGroup RationalFiniteAdeleRing x)

noncomputable def multiplicativePrimeToPAssembledPrincipalSubgroup
    (p : ℕ) (hp : p.Prime) (N : ℕ) :
    Subgroup (MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing) :=
  multiplicativeFiniteAdeleIntegralSubgroup ⊓
    Subgroup.comap (multiplicativeFiniteAdeleAwayRestrictionPointHom p hp)
      (multiplicativeAwayFromPPrincipalSubgroup p hp N)

theorem multiplicativePrimeToPAssembledPrincipalSubgroup_isCompactOpen
    (p : ℕ) (hp : p.Prime) (N : ℕ) (hN : N ≠ 0) :
    @IsCompact
        (MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing)
        multiplicativeFiniteAdelePointTopology
        (multiplicativePrimeToPAssembledPrincipalSubgroup p hp N : Set _) ∧
      @IsOpen
        (MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing)
        multiplicativeFiniteAdelePointTopology
        (multiplicativePrimeToPAssembledPrincipalSubgroup p hp N : Set _) := by
  letI : TopologicalSpace
      (MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing) :=
    multiplicativeFiniteAdelePointTopology
  letI : TopologicalSpace
      (MultiplicativeAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
    multiplicativeAwayFromPPointTopology
  have hAwayCompactOpen :=
    multiplicativeAwayFromPPrincipalSubgroup_isCompactOpen p hp N hN
  have hAwayClosed : IsClosed
      (multiplicativeAwayFromPPrincipalSubgroup p hp N :
        Set (MultiplicativeAwayFromPGroup.Points
          (RationalAwayFromPAdeleRing p hp))) := by
    rw [multiplicativeAwayFromPPrincipalSubgroup_coe]
    apply IsClosed.inter
    · change IsClosed
        ({g : MultiplicativeAwayFromPGroup.Points
            (RationalAwayFromPAdeleRing p hp) |
          g (LaurentPolynomial.T 1) ∈ rationalAwayFromPIntegralSet p hp} ∩
          {g | g (LaurentPolynomial.T (-1)) ∈ rationalAwayFromPIntegralSet p hp})
      exact IsClosed.inter
        ((RationalAwayFromPIntegralSet.isClosed p hp).preimage
          (AffineGroupHopf.Points.evaluation_continuous
            MultiplicativeAwayFromPGroup (RationalAwayFromPAdeleRing p hp)
            (LaurentPolynomial.T 1)))
        ((RationalAwayFromPIntegralSet.isClosed p hp).preimage
          (AffineGroupHopf.Points.evaluation_continuous
            MultiplicativeAwayFromPGroup (RationalAwayFromPAdeleRing p hp)
            (LaurentPolynomial.T (-1))))
    · exact multiplicativeAwayFromPPrincipalCongruenceLocus_isClosed p hp N hN
  change IsCompact
      ((multiplicativeFiniteAdeleIntegralSubgroup : Set _) ∩
        (multiplicativeFiniteAdeleAwayRestrictionPointHom p hp) ⁻¹'
          (multiplicativeAwayFromPPrincipalSubgroup p hp N : Set _)) ∧
    IsOpen
      ((multiplicativeFiniteAdeleIntegralSubgroup : Set _) ∩
        (multiplicativeFiniteAdeleAwayRestrictionPointHom p hp) ⁻¹'
          (multiplicativeAwayFromPPrincipalSubgroup p hp N : Set _))
  exact ⟨
    multiplicativeFiniteAdeleIntegralSubgroup_isCompact.inter_right
      (hAwayClosed.preimage
        (multiplicativeFiniteAdeleAwayRestrictionPointHom_continuous p hp)),
    multiplicativeFiniteAdeleIntegralSubgroup_isOpen.inter
      (hAwayCompactOpen.2.preimage
        (multiplicativeFiniteAdeleAwayRestrictionPointHom_continuous p hp))⟩

noncomputable def toricTargetPrimeToPFiniteAdelicLevel
    (p : ℕ) (hp : p.Prime) (c : ModularPrincipalLevelIndex p) :
    FiniteAdelicLevel ModularCurveToricTarget.group :=
  ⟨Subgroup.comap
      (AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing)
        ModularCurveToricTarget.toCover)
      (standardModularCoverPrimeToPFiniteAdelicLevel p hp c).subgroup ⊓
    Subgroup.comap
      (AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing)
        ModularCurveToricTarget.toTorus)
      (multiplicativePrimeToPAssembledPrincipalSubgroup p hp c.1)⟩

noncomputable def toricTargetPrimeToPAwayFromPLevel
    (p : ℕ) (hp : p.Prime) (c : ModularPrincipalLevelIndex p) :
    AwayFromPLevel p hp ModularCurveToricTarget.group :=
  ⟨Subgroup.comap
      (AffineGroupHopf.Hom.pointsMap (A := RationalAwayFromPAdeleRing p hp)
        ModularCurveToricTarget.toCover)
      (standardModularCoverPrimeToPPrincipalLevel p hp c).subgroup ⊓
    Subgroup.comap
      (AffineGroupHopf.Hom.pointsMap (A := RationalAwayFromPAdeleRing p hp)
        ModularCurveToricTarget.toTorus)
      (multiplicativeAwayFromPPrincipalSubgroup p hp c.1)⟩

theorem toricTargetPrimeToPFiniteAdelicLevel_mapsTo_cover
    (p : ℕ) (hp : p.Prime) (c : ModularPrincipalLevelIndex p) :
    (toricTargetPrimeToPFiniteAdelicLevel p hp c).MapsTo
      (standardModularCoverPrimeToPFiniteAdelicLevel p hp c)
      ModularCurveToricTarget.toCover := by
  rintro y ⟨x, hx, rfl⟩
  exact hx.1

theorem toricTargetPrimeToPAwayFromPLevel_mapsTo_cover
    (p : ℕ) (hp : p.Prime) (c : ModularPrincipalLevelIndex p) :
    (toricTargetPrimeToPAwayFromPLevel p hp c).MapsTo
      (standardModularCoverPrimeToPPrincipalLevel p hp c)
      ModularCurveToricTarget.toCover := by
  rintro y ⟨x, hx, rfl⟩
  exact hx.1

theorem toricTargetPrimeToPFiniteAdelicLevel_isCompactOpen
    (p : ℕ) (hp : p.Prime) (c : ModularPrincipalLevelIndex p) :
    (toricTargetPrimeToPFiniteAdelicLevel p hp c).IsCompactOpen := by
  letI : TopologicalSpace
      (ModularCurveToricTarget.group.Points RationalFiniteAdeleRing) :=
    toricTargetFiniteAdelePointTopology
  letI : TopologicalSpace
      (ModularCurveShimura.rationalGroup.Points RationalFiniteAdeleRing) :=
    generalLinearTwoFiniteAdelePointTopology
  letI : TopologicalSpace
      (MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing) :=
    multiplicativeFiniteAdelePointTopology
  let e : ModularCurveToricTarget.group.Points RationalFiniteAdeleRing ≃ₜ
      ModularCurveShimura.rationalGroup.Points RationalFiniteAdeleRing ×
        MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing :=
    AffineGroupHopf.pointsDirectProductHomeomorph_evaluationTopology
      (G := ModularCurveShimura.rationalGroup)
      (H := MultiplicativeFiniteAdeleGroup)
      (A := RationalFiniteAdeleRing)
  have hCover := standardModularCoverPrimeToPFiniteAdelicLevel_isCompactOpen p hp c
  have hTorus := multiplicativePrimeToPAssembledPrincipalSubgroup_isCompactOpen
    p hp c.1 c.ne_zero
  have hset :
      ((toricTargetPrimeToPFiniteAdelicLevel p hp c).subgroup : Set _) =
        e ⁻¹' (((standardModularCoverPrimeToPFiniteAdelicLevel p hp c).subgroup : Set _) ×ˢ
          (multiplicativePrimeToPAssembledPrincipalSubgroup p hp c.1 : Set _)) := by
    ext g
    rfl
  constructor
  · change IsCompact
      ((toricTargetPrimeToPFiniteAdelicLevel p hp c).subgroup :
        Set (ModularCurveToricTarget.group.Points RationalFiniteAdeleRing))
    rw [hset]
    exact e.isCompact_preimage.mpr (hCover.1.prod hTorus.1)
  · change IsOpen
      ((toricTargetPrimeToPFiniteAdelicLevel p hp c).subgroup :
        Set (ModularCurveToricTarget.group.Points RationalFiniteAdeleRing))
    rw [hset]
    exact e.isOpen_preimage.mpr (hCover.2.prod hTorus.2)

theorem toricTargetPrimeToPAwayFromPLevel_isCompactOpen
    (p : ℕ) (hp : p.Prime) (c : ModularPrincipalLevelIndex p) :
    (toricTargetPrimeToPAwayFromPLevel p hp c).IsCompactOpen := by
  letI : TopologicalSpace
      (ModularCurveToricTarget.group.Points (RationalAwayFromPAdeleRing p hp)) :=
    toricTargetAwayFromPPointTopology
  letI : TopologicalSpace
      (ModularCurveShimura.rationalGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
    generalLinearTwoAwayFromPPointTopology (q := p) (hq := hp)
  letI : TopologicalSpace
      (MultiplicativeAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
    multiplicativeAwayFromPPointTopology
  let e : ModularCurveToricTarget.group.Points (RationalAwayFromPAdeleRing p hp) ≃ₜ
      ModularCurveShimura.rationalGroup.Points (RationalAwayFromPAdeleRing p hp) ×
        MultiplicativeAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp) :=
    AffineGroupHopf.pointsDirectProductHomeomorph_evaluationTopology
      (G := ModularCurveShimura.rationalGroup)
      (H := MultiplicativeAwayFromPGroup)
      (A := RationalAwayFromPAdeleRing p hp)
  have hCover := standardModularCoverPrimeToPPrincipalLevel_isCompactOpen p hp c
  have hTorus := multiplicativeAwayFromPPrincipalSubgroup_isCompactOpen
    p hp c.1 c.ne_zero
  have hset :
      ((toricTargetPrimeToPAwayFromPLevel p hp c).subgroup : Set _) =
        e ⁻¹' (((standardModularCoverPrimeToPPrincipalLevel p hp c).subgroup : Set _) ×ˢ
          (multiplicativeAwayFromPPrincipalSubgroup p hp c.1 : Set _)) := by
    ext g
    rfl
  constructor
  · change IsCompact
      ((toricTargetPrimeToPAwayFromPLevel p hp c).subgroup :
        Set (ModularCurveToricTarget.group.Points
          (RationalAwayFromPAdeleRing p hp)))
    rw [hset]
    exact e.isCompact_preimage.mpr (hCover.1.prod hTorus.1)
  · change IsOpen
      ((toricTargetPrimeToPAwayFromPLevel p hp c).subgroup :
        Set (ModularCurveToricTarget.group.Points
          (RationalAwayFromPAdeleRing p hp)))
    rw [hset]
    exact e.isOpen_preimage.mpr (hCover.2.prod hTorus.2)

end VasiuICM
