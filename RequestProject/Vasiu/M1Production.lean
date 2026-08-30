import RequestProject.Vasiu.ModularCurveLiteralSemantics
import RequestProject.Vasiu.ModularCurveCMReciprocity
import RequestProject.Vasiu.ModularCurveToricTarget
import RequestProject.Vasiu.StandardModularGroupModels
import RequestProject.Vasiu.StandardModularIntegralModels
import RequestProject.Vasiu.StandardModularPAdicLevel
import RequestProject.Vasiu.StandardModularFixedPAdicCompatibility
import RequestProject.Vasiu.StandardModularFiniteAdeleLevel
import RequestProject.Vasiu.StandardModularPointTopology
import RequestProject.Vasiu.StandardModularGL2FiniteAdeleLevel
import RequestProject.Vasiu.StandardModularToricTargetFiniteAdeleLevel
import RequestProject.Vasiu.StandardModularAdjointLevels
import RequestProject.Vasiu.StandardModularGL2PAdicCompactness
import RequestProject.Vasiu.StandardModularToricTargetPAdicCompactness
import RequestProject.Vasiu.StandardModularGL2FiniteAdeleCompactness
import RequestProject.Vasiu.StandardModularToricTargetFiniteAdeleCompactness
import RequestProject.Vasiu.StandardModularGL2AwayFromPCompactness
import RequestProject.Vasiu.StandardModularToricTargetAwayFromPCompactness
import RequestProject.Vasiu.StandardModularM1Nondegeneracy
import RequestProject.Vasiu.GL2AdjointFppfSurjective
import RequestProject.Vasiu.StandardModularGoodEmbedding
import RequestProject.Vasiu.StandardModularFullLevelComplexReduction
import RequestProject.Vasiu.StandardModularRationalHodgeStabilizer
import RequestProject.Vasiu.StandardModularHodgePeriod
import RequestProject.Vasiu.StandardModularPeriodCoordinate
import RequestProject.Vasiu.StandardModularEllipticLattice
import RequestProject.Vasiu.StandardModularEllipticLatticeModuli
import RequestProject.Vasiu.StandardModularPeriodLatticeQuotient
import RequestProject.Vasiu.StandardModularPeriodWeierstrass

/-!
# M1 production root

This is the only module permitted to claim progress toward an honest M1
instance. It roots the actual modular objects and assembles the twelve proved
anti-vacuity clauses at their exact dependent indices. It does not construct
the Va3 source package, a nonconstant tower, or nontrivial transfer, and hence
does not declare an unconditional M1 theorem.

Adding an import here is not enough to retire a dependency. A future
declaration must use the imported mathematics to remove a named input from the
forward constructor ending at `actualTargetMSpine`.
-/

namespace VasiuICM
namespace M1Production

/-- The represented rational group of the current modular witness. -/
noncomputable abbrev modularGroup := ModularCurveShimura.rationalGroup

/-! The exact field-valued represented closure now has an object-level
source-faithful rank-one certificate.  This is a concrete producer for the
split-presentation obligation; the independent reductivity theorem below
remains a separate, unresolved source interface. -/
noncomputable def modularClosureSourceFaithfulRankOneData
    (p : ℕ) (hp : p.Prime)
    (K : Type) [Field K] [Algebra (IntLocalizedAt p hp) K] :
    letI : Algebra (StandardModularZariskiClosure.input p hp).R K := by
      change Algebra (IntLocalizedAt p hp) K
      infer_instance
    SourceFaithfulSplitRankOne.Data
      ((StandardModularZariskiClosure.closureData p hp).closureGroup.baseChange K) :=
  by
    letI : Algebra (StandardModularZariskiClosure.input p hp).R K := by
      change Algebra (IntLocalizedAt p hp) K
      infer_instance
    exact StandardModularReductivity.exactData p hp K

/-! The complete source-faithful rank-one criterion is exposed at the same
exact represented determinant-one fibre.  This closes the presentation work
of Gate 3A; it is intentionally not coerced into Gate 3B's reductivity
premise. -/
noncomputable def modularClosureSourceFaithfulSplitRankOneCriterion
    (p : ℕ) (hp : p.Prime)
    (K : Type) [Field K] [Algebra (IntLocalizedAt p hp) K] :
    letI : Algebra (StandardModularZariskiClosure.input p hp).R K := by
      change Algebra (IntLocalizedAt p hp) K
      infer_instance
    SourceFaithfulSplitRankOne.Criterion
      (StandardModularZariskiClosure.closureFibreSpecialLinear p hp K).toAffineGroup :=
  by
    letI : Algebra (StandardModularZariskiClosure.input p hp).R K := by
      change Algebra (IntLocalizedAt p hp) K
      infer_instance
    exact StandardModularReductivity.exactRankOneCriterion p hp K

/-- The M1 cover group is the literal standard represented `GL_2`, certified
by an actual coordinate Hopf-algebra isomorphism rather than by the defective
weighted-root-generation predicate.  This does not yet certify the adjoint
group or replace the integral-model carrier. -/
noncomputable def modularGroupStandardModel :
    StandardModularModelIdentification modularGroup :=
  StandardModularModelIdentification.generalLinearTwo ℚ

/-- The standard modular cover model over `Z_(p)`, constructed without the
legacy reductivity predicate. -/
noncomputable def modularCoverIntegralModel (p : ℕ) (hp : p.Prime) :
    FixedStandardIntegralModelAtP p hp modularGroup :=
  FixedStandardIntegralModelAtP.generalLinearTwo p hp

/-- The standard distinct target model `GL_2 x G_m` over `Z_(p)`, likewise
constructed without the legacy reductivity predicate. -/
noncomputable def modularTargetIntegralModel (p : ℕ) (hp : p.Prime) :
    FixedStandardIntegralModelAtP p hp ModularCurveToricTarget.group :=
  FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative p hp

/-- The actual cover level `GL_2(Z_p) <= GL_2(Q_p)`. -/
noncomputable def modularCoverPAdicLevel (p : ℕ) [Fact p.Prime] :
    PAdicLevel p (Fact.out) modularGroup :=
  ⟨(modularCoverIntegralModel p (Fact.out)).padicIntegralLevel p⟩

/-- The actual target level `(GL_2 x G_m)(Z_p) <=
(GL_2 x G_m)(Q_p)`. -/
noncomputable def modularTargetPAdicLevel (p : ℕ) [Fact p.Prime] :
    PAdicLevel p (Fact.out) ModularCurveToricTarget.group :=
  ⟨(modularTargetIntegralModel p (Fact.out)).padicIntegralLevel p⟩

/-- The canonical modular cover level at `p` is compact open. -/
theorem modularCoverPAdicLevel_isCompactOpen
    (p : ℕ) [Fact p.Prime] :
    (modularCoverPAdicLevel p).IsCompactOpen := by
  simpa [modularCoverPAdicLevel, modularCoverIntegralModel] using
    VasiuICM.fixedCoverPAdicLevel_isCompactOpen p (Fact.out)

/-- The canonical modular target level at `p` is compact open. -/
theorem modularTargetPAdicLevel_isCompactOpen
    (p : ℕ) [Fact p.Prime] :
    (modularTargetPAdicLevel p).IsCompactOpen := by
  simpa [modularTargetPAdicLevel, modularTargetIntegralModel] using
    VasiuICM.fixedTargetPAdicLevel_isCompactOpen p (Fact.out)

/-- The fixed target p-adic level maps into the fixed cover p-adic level under
the first projection. -/
theorem modularTargetPAdicLevel_mapsTo_cover
    (p : ℕ) [Fact p.Prime] :
    (modularTargetPAdicLevel p).MapsTo (modularCoverPAdicLevel p)
      ModularCurveToricTarget.toCover := by
  simpa [modularTargetPAdicLevel, modularCoverPAdicLevel,
    modularTargetIntegralModel, modularCoverIntegralModel] using
    fixedTargetPAdicLevel_mapsTo_cover p (Fact.out)

/-- The actual adjoint p-adic level, obtained as the image of the fixed cover
level under `GL_2 -> PGL_2`. -/
noncomputable def modularAdjointPAdicLevel (p : ℕ) [Fact p.Prime] :
    PAdicLevel p (Fact.out) ModularCurveShimura.adjointGroup :=
  standardModularAdjointPAdicLevel p (Fact.out)

/-- The canonical modular adjoint level at `p` is compact open. -/
theorem modularAdjointPAdicLevel_isCompactOpen
    (p : ℕ) [Fact p.Prime] :
    (modularAdjointPAdicLevel p).IsCompactOpen := by
  simpa [modularAdjointPAdicLevel] using
    standardModularAdjointPAdicLevel_isCompactOpen p (Fact.out)

/-- The fixed cover p-adic level maps onto the fixed adjoint image level. -/
theorem modularCoverPAdicLevel_mapsTo_adjoint
    (p : ℕ) [Fact p.Prime] :
    (modularCoverPAdicLevel p).MapsTo (modularAdjointPAdicLevel p)
      GL2Adjoint.adjointQuotient := by
  simpa [modularCoverPAdicLevel, modularAdjointPAdicLevel] using
    standardModularCoverPAdicLevel_mapsTo_adjoint p (Fact.out)

/-- The actual finite adele ring of the modular reflex field `Q`. -/
noncomputable abbrev modularFiniteAdeleRing := RationalFiniteAdeleRing

/-- The ring-level integral finite-adele locus `\prod_v Z_v` inside `A_f`.

This is not yet the compact-open subgroup of represented group points
`G(A_f)`: it is the finite-adele ring-level object that the next point-space
topology construction must transport through the fixed standard group models. -/
noncomputable def modularIntegralFiniteAdeleSet :
    Set modularFiniteAdeleRing :=
  rationalFiniteAdeleIntegralSet

theorem modularIntegralFiniteAdeleSet_isOpen :
    IsOpen modularIntegralFiniteAdeleSet :=
  rationalFiniteAdeleIntegralSet_isOpen

/-- The explicit evaluation topology on modular cover finite-adele points. -/
noncomputable def modularCoverFiniteAdelePointTopology :
    TopologicalSpace (modularGroup.Points modularFiniteAdeleRing) :=
  AffineGroupHopf.Points.evaluationTopology modularGroup modularFiniteAdeleRing

/-- The explicit evaluation topology on modular target finite-adele points. -/
noncomputable def modularTargetFiniteAdelePointTopology :
    TopologicalSpace (ModularCurveToricTarget.group.Points modularFiniteAdeleRing) :=
  AffineGroupHopf.Points.evaluationTopology
    ModularCurveToricTarget.group modularFiniteAdeleRing

theorem modularCoverFiniteAdelePoint_eval_continuous
    (x : modularGroup.Coord) :
    @Continuous (modularGroup.Points modularFiniteAdeleRing) modularFiniteAdeleRing
      modularCoverFiniteAdelePointTopology _ (fun f => f x) :=
  AffineGroupHopf.Points.evaluation_continuous modularGroup
    modularFiniteAdeleRing x

/-- The actual integral finite-adelic level of the modular cover, identified
with `GL_2(A_f)` through the standard represented model. -/
noncomputable def modularCoverFiniteAdelicLevel :
    FiniteAdelicLevel modularGroup :=
  ⟨generalLinearTwoFiniteAdeleIntegralLevel⟩

theorem modularCoverFiniteAdelicLevel_isOpen :
    @IsOpen (modularGroup.Points modularFiniteAdeleRing)
      modularCoverFiniteAdelePointTopology
      (modularCoverFiniteAdelicLevel.subgroup :
        Set (modularGroup.Points modularFiniteAdeleRing)) :=
  generalLinearTwoFiniteAdeleIntegralLevel_isOpen

/-- The canonical modular cover level in finite-adelic points is compact
open. -/
theorem modularCoverFiniteAdelicLevel_isCompactOpen :
    modularCoverFiniteAdelicLevel.IsCompactOpen := by
  simpa [modularCoverFiniteAdelicLevel] using
    generalLinearTwoFiniteAdelicLevel_isCompactOpen

/-- The actual integral finite-adelic level of the distinct target
`GL_2 x G_m`. -/
noncomputable def modularTargetFiniteAdelicLevel :
    FiniteAdelicLevel ModularCurveToricTarget.group :=
  toricTargetFiniteAdelicLevel

theorem modularTargetFiniteAdelicLevel_isOpen :
    @IsOpen (ModularCurveToricTarget.group.Points modularFiniteAdeleRing)
      modularTargetFiniteAdelePointTopology
      (modularTargetFiniteAdelicLevel.subgroup :
        Set (ModularCurveToricTarget.group.Points modularFiniteAdeleRing)) :=
  toricTargetFiniteAdelicLevel_isOpen

/-- The canonical modular target level in finite-adelic points is compact
open. -/
theorem modularTargetFiniteAdelicLevel_isCompactOpen :
    modularTargetFiniteAdelicLevel.IsCompactOpen := by
  simpa [modularTargetFiniteAdelicLevel] using
    toricTargetFiniteAdelicLevel_isCompactOpen

/-- The constructed target finite-adelic level maps into the constructed cover
level under the first projection. -/
theorem modularTargetFiniteAdelicLevel_mapsTo_cover :
    modularTargetFiniteAdelicLevel.MapsTo modularCoverFiniteAdelicLevel
      ModularCurveToricTarget.toCover := by
  simpa [modularTargetFiniteAdelicLevel, modularCoverFiniteAdelicLevel] using
    toricTargetFiniteAdelicLevel_mapsTo_cover

/-- The actual adjoint full finite-adelic level, obtained as the image of the
fixed cover level under `GL_2 -> PGL_2`. -/
noncomputable def modularAdjointFiniteAdelicLevel :
    FiniteAdelicLevel ModularCurveShimura.adjointGroup :=
  standardModularAdjointFiniteAdelicLevel

/-- The canonical full finite-adelic adjoint level is compact open. -/
theorem modularAdjointFiniteAdelicLevel_isCompactOpen :
    modularAdjointFiniteAdelicLevel.IsCompactOpen := by
  simpa [modularAdjointFiniteAdelicLevel] using
    standardModularAdjointFiniteAdelicLevel_isCompactOpen

/-- The fixed cover finite-adelic level maps onto the fixed adjoint image
level. -/
theorem modularCoverFiniteAdelicLevel_mapsTo_adjoint :
    modularCoverFiniteAdelicLevel.MapsTo modularAdjointFiniteAdelicLevel
      GL2Adjoint.adjointQuotient := by
  simpa [modularCoverFiniteAdelicLevel, modularAdjointFiniteAdelicLevel] using
    standardModularCoverFiniteAdelicLevel_mapsTo_adjoint

/-- The direct integral cover level away from `p`. -/
noncomputable def modularCoverAwayFromPLevel
    (p : ℕ) (hp : p.Prime) :
    AwayFromPLevel p hp modularGroup :=
  standardModularCoverAwayFromPLevel p hp

/-- The direct integral target level away from `p`. -/
noncomputable def modularTargetAwayFromPLevel
    (p : ℕ) (hp : p.Prime) :
    AwayFromPLevel p hp ModularCurveToricTarget.group :=
  toricTargetAwayFromPLevel p hp

/-- The adjoint image of the direct integral cover level away from `p`. -/
noncomputable def modularAdjointAwayFromPLevel
    (p : ℕ) (hp : p.Prime) :
    AwayFromPLevel p hp ModularCurveShimura.adjointGroup :=
  standardModularAdjointAwayFromPLevel p hp

/-- The canonical adjoint level away from `p` is compact open. -/
theorem modularAdjointAwayFromPLevel_isCompactOpen
    (p : ℕ) (hp : p.Prime) :
    (modularAdjointAwayFromPLevel p hp).IsCompactOpen := by
  simpa [modularAdjointAwayFromPLevel] using
    standardModularAdjointAwayFromPLevel_isCompactOpen p hp

/-- The direct integral cover level away from `p` is compact open. -/
theorem modularCoverAwayFromPLevel_isCompactOpen
    (p : ℕ) (hp : p.Prime) :
    (modularCoverAwayFromPLevel p hp).IsCompactOpen := by
  simpa [modularCoverAwayFromPLevel,
    standardModularCoverAwayFromPLevel] using
    standardModularCoverAwayFromPIntegralLevel_isCompactOpen p hp

/-- The direct integral target level away from `p` is compact open. -/
theorem modularTargetAwayFromPLevel_isCompactOpen
    (p : ℕ) (hp : p.Prime) :
    (modularTargetAwayFromPLevel p hp).IsCompactOpen := by
  simpa [modularTargetAwayFromPLevel, toricTargetAwayFromPLevel] using
    toricTargetAwayFromPIntegralLevel_isCompactOpen
      (ell := p) (hell := hp)

/-- The direct target level away from `p` maps into the direct cover level. -/
theorem modularTargetAwayFromPLevel_mapsTo_cover
    (p : ℕ) (hp : p.Prime) :
    (modularTargetAwayFromPLevel p hp).MapsTo
      (modularCoverAwayFromPLevel p hp) ModularCurveToricTarget.toCover := by
  simpa [modularTargetAwayFromPLevel, modularCoverAwayFromPLevel] using
    toricTargetAwayFromPLevel_mapsTo_cover p hp

/-- The direct cover level maps onto its fixed adjoint image level. -/
theorem modularCoverAwayFromPLevel_mapsTo_adjoint
    (p : ℕ) (hp : p.Prime) :
    (modularCoverAwayFromPLevel p hp).MapsTo
      (modularAdjointAwayFromPLevel p hp) GL2Adjoint.adjointQuotient := by
  simpa [modularCoverAwayFromPLevel, modularAdjointAwayFromPLevel] using
    standardModularCoverAwayFromPLevel_mapsTo_adjoint p hp

theorem modularTargetFiniteAdelePoint_eval_continuous
    (x : ModularCurveToricTarget.group.Coord) :
    @Continuous (ModularCurveToricTarget.group.Points modularFiniteAdeleRing)
      modularFiniteAdeleRing modularTargetFiniteAdelePointTopology _
      (fun f => f x) :=
  AffineGroupHopf.Points.evaluation_continuous
    ModularCurveToricTarget.group modularFiniteAdeleRing x

/-- The already constructed full point-set Shimura tower. This is not the
complex Shimura scheme required by the canonical-model stage. -/
abbrev modularPointSetTower := ModularCurveShimura.ComplexShimuraTowerPoints

/-- The standard CM point currently available on the point-set tower. -/
noncomputable def standardCMPoint : modularPointSetTower :=
  ModularCurveShimura.standardSpecialTowerPoint

theorem standardCMPoint_isSpecial :
    ModularCurveShimura.IsSpecialTowerPoint standardCMPoint :=
  ModularCurveShimura.standardSpecialTowerPoint_isSpecial

/-- The exact full-level cover quotient admits an actual Hodge-domain
representative at finite-adelic coordinate `1`.  This is the quotient-level
strong-approximation input for the still-open analytic modular uniformization;
it is not itself a canonical-model theorem. -/
noncomputable def modularFullLevelIdentityRepresentative
    (x : ModularCurveShimura.ComplexShimuraPoints
      StandardModularFullLevelComplexReduction.fullLevel) :
    ModularCurveShimura.HodgeDomain :=
  StandardModularFullLevelComplexReduction.identityRepresentative x

theorem modularFullLevelIdentityRepresentative_spec
    (x : ModularCurveShimura.ComplexShimuraPoints
      StandardModularFullLevelComplexReduction.fullLevel) :
    x = Quotient.mk (ModularCurveShimura.complexUniformizationSetoid
      StandardModularFullLevelComplexReduction.fullLevel)
      (modularFullLevelIdentityRepresentative x, 1) :=
  StandardModularFullLevelComplexReduction.identityRepresentative_spec x

/-- The full-level reduction is consumed here as an actual equivalence with
the represented rational Hodge quotient.  The analytic comparison with the
modular `j`-line remains a separate Gate 3C obligation. -/
noncomputable def modularFullLevelRationalHodgeEquiv :
    StandardModularFullLevelComplexReduction.RationalHodgeQuotient ≃
      ModularCurveShimura.ComplexShimuraPoints
        StandardModularFullLevelComplexReduction.fullLevel :=
  StandardModularFullLevelComplexReduction.fullLevelRationalHodgeEquiv

/-- The actual period coordinate of a represented modular Hodge point.  This
is the point-level input for the still-open comparison of the normalized
rational Hodge quotient with the complex `j`-line. -/
noncomputable def modularHodgePeriod
    (J : ModularCurveShimura.HodgeDomain) : ℂ :=
  StandardModularHodgePeriod.period J

theorem modularHodgePeriod_im_ne_zero
    (J : ModularCurveShimura.HodgeDomain) :
    (modularHodgePeriod J).im ≠ 0 :=
  StandardModularHodgePeriod.period_im_ne_zero J

/-- The represented modular Hodge domain is exactly the non-real period
coordinate space.  This is the point-level comparison input for the pending
period-lattice/elliptic-moduli identification. -/
noncomputable def modularHodgePeriodEquiv :
    ModularCurveShimura.HodgeDomain ≃
      StandardModularPeriodCoordinate.NonRealComplex where
  toFun J := ⟨modularHodgePeriod J, modularHodgePeriod_im_ne_zero J⟩
  invFun := StandardModularPeriodCoordinate.hodgePointOfPeriod
  left_inv J := by
    apply Subtype.ext
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    have hmatrix := StandardModularPeriodCoordinate.coordinateMatrix_period J
    simpa [modularHodgePeriod, StandardModularPeriodCoordinate.hodgePointOfPeriod,
      StandardModularPeriodCoordinate.coordinateGL] using
      congrArg (fun M : StandardModularPeriodCoordinate.HodgeMatrix => M i j)
        hmatrix
  right_inv τ := by
    apply Subtype.ext
    simpa [modularHodgePeriod] using
      StandardModularPeriodCoordinate.period_hodgePointOfPeriod τ

theorem modularHodgePeriod_rationalConjugation
    (q : ModularCurveShimura.RationalGL2)
    (J : ModularCurveShimura.HodgeDomain) :
    modularHodgePeriod
        (StandardModularHodgePeriod.rationalConjugateHodgePoint q J) =
      (((ModularCurveShimura.rationalToRealGL2 q :
          StandardModularHodgePeriod.HodgeMatrix) 0 0 : ℂ) *
          modularHodgePeriod J -
        ((ModularCurveShimura.rationalToRealGL2 q :
          StandardModularHodgePeriod.HodgeMatrix) 0 1 : ℂ)) /
        (((ModularCurveShimura.rationalToRealGL2 q :
          StandardModularHodgePeriod.HodgeMatrix) 1 1 : ℂ) -
          ((ModularCurveShimura.rationalToRealGL2 q :
            StandardModularHodgePeriod.HodgeMatrix) 1 0 : ℂ) *
            modularHodgePeriod J) := by
  simpa [modularHodgePeriod] using
    StandardModularHodgePeriod.period_rational_conjugation q J

/-- The normalized full-level rational Hodge relation is generated by the
actual represented integral matrix group.  This is the exact stabilizer
input for the pending descent of the classical modular `j`-invariant. -/
theorem modularRationalHodgeRel_iff_exists_integralMatrixPoint
    (x y : ModularCurveShimura.HodgeDomain) :
    StandardModularFullLevelComplexReduction.rationalHodgeRel x y ↔
      ∃ z : StandardModularFullLevelReduction.IntegralMatrixGL2,
        y.1 = ModularCurveShimura.rationalToRealGL2
            (StandardModularRationalHodgeStabilizer.integralMatrixPoint z) * x.1 *
          (ModularCurveShimura.rationalToRealGL2
            (StandardModularRationalHodgeStabilizer.integralMatrixPoint z))⁻¹ :=
  StandardModularRationalHodgeStabilizer.rationalHodgeRel_iff_exists_integralMatrixPoint
    x y

/-! The non-real period now produces an actual complex period pair and its
integral lattice.  The scaled lattice inclusion is the first honest
elliptic-moduli comparison datum; it is stronger than merely recording the
fractional-linear period formula and remains indexed by the represented
integral matrix. -/
noncomputable def modularHodgePeriodPair
    (J : ModularCurveShimura.HodgeDomain) : PeriodPair :=
  StandardModularEllipticLattice.periodPair J

noncomputable def modularHodgePeriodLattice
    (J : ModularCurveShimura.HodgeDomain) : Submodule ℤ ℂ :=
  StandardModularEllipticLattice.periodLattice J

theorem modularHodgePeriodLattice_mem_iff
    (J : ModularCurveShimura.HodgeDomain) (z : ℂ) :
    z ∈ modularHodgePeriodLattice J ↔
      ∃ m n : ℤ, m * (1 : ℂ) + n * modularHodgePeriod J = z := by
  simpa [modularHodgePeriodLattice, modularHodgePeriod] using
    (StandardModularEllipticLattice.periodLattice_mem_iff J z)

theorem modularHodgePeriodLattice_scaled_mem
    (z : StandardModularFullLevelReduction.IntegralMatrixGL2)
    (J : ModularCurveShimura.HodgeDomain) {w : ℂ}
    (hw : w ∈ modularHodgePeriodLattice
      (StandardModularHodgePeriod.rationalConjugateHodgePoint
        (StandardModularRationalHodgeStabilizer.integralMatrixPoint z) J)) :
    ((z 1 1 : ℤ) : ℂ) * w - ((z 1 0 : ℤ) : ℂ) * modularHodgePeriod J * w ∈
      modularHodgePeriodLattice J := by
  simpa [modularHodgePeriodLattice, modularHodgePeriod] using
    (StandardModularEllipticLattice.scaled_periodLattice_mem z J
      (w := w) (by simpa [modularHodgePeriodLattice] using hw))

theorem modularHodgePeriodLattice_scaled_mem_iff
    (z : StandardModularFullLevelReduction.IntegralMatrixGL2)
    (J : ModularCurveShimura.HodgeDomain) {w : ℂ} :
    w ∈ modularHodgePeriodLattice
        (StandardModularHodgePeriod.rationalConjugateHodgePoint
          (StandardModularRationalHodgeStabilizer.integralMatrixPoint z) J) ↔
      (((z 1 1 : ℤ) : ℂ) - ((z 1 0 : ℤ) : ℂ) * modularHodgePeriod J) * w ∈
        modularHodgePeriodLattice J := by
  simpa [modularHodgePeriodLattice, modularHodgePeriod] using
    (StandardModularEllipticLattice.scaled_periodLattice_mem_iff z J
      (w := w))

theorem modularHodgePeriodLattice_scaled_preimage_eq
    (z : StandardModularFullLevelReduction.IntegralMatrixGL2)
    (J : ModularCurveShimura.HodgeDomain) :
    {w : ℂ |
        (((z 1 1 : ℤ) : ℂ) - ((z 1 0 : ℤ) : ℂ) * modularHodgePeriod J) * w ∈
          modularHodgePeriodLattice J} =
      (modularHodgePeriodLattice
        (StandardModularHodgePeriod.rationalConjugateHodgePoint
          (StandardModularRationalHodgeStabilizer.integralMatrixPoint z) J) :
        Set ℂ) := by
  simpa [modularHodgePeriodLattice, modularHodgePeriod] using
    (StandardModularEllipticLattice.scaled_periodLattice_preimage_eq z J)

/-! The represented period lattice now has an actual homothety moduli class.
The comparison with the algebraic Weierstrass moduli in the `j`-line remains
the next Gate 3C theorem. -/
noncomputable def modularHodgePeriodLatticeModuliClass
    (J : ModularCurveShimura.HodgeDomain) :
    StandardModularEllipticLatticeModuli.PeriodLatticeModuli :=
  StandardModularEllipticLatticeModuli.periodLatticeModuliClass J

theorem modularHodgePeriodLatticeModuliClass_integral_invariant
    (z : StandardModularFullLevelReduction.IntegralMatrixGL2)
    (J : ModularCurveShimura.HodgeDomain) :
    modularHodgePeriodLatticeModuliClass
        (StandardModularHodgePeriod.rationalConjugateHodgePoint
          (StandardModularRationalHodgeStabilizer.integralMatrixPoint z) J) =
      modularHodgePeriodLatticeModuliClass J := by
  simpa [modularHodgePeriodLatticeModuliClass] using
    (StandardModularEllipticLatticeModuli.periodLatticeModuliClass_integral_invariant
      z J)

/-! The exact integral invariance now descends through the represented
rational Hodge quotient and then across the full-level quotient equivalence.
This is the quotient-level period object used by the pending comparison with
the complex elliptic Weierstrass moduli. -/
noncomputable def modularRationalHodgePeriodLatticeModuliClass
    (x : StandardModularFullLevelComplexReduction.RationalHodgeQuotient) :
    StandardModularEllipticLatticeModuli.PeriodLatticeModuli :=
  StandardModularPeriodLatticeQuotient.rationalHodgePeriodLatticeModuliClass x

@[simp]
theorem modularRationalHodgePeriodLatticeModuliClass_mk
    (J : ModularCurveShimura.HodgeDomain) :
    modularRationalHodgePeriodLatticeModuliClass
      (Quotient.mk StandardModularFullLevelComplexReduction.rationalHodgeSetoid J) =
        modularHodgePeriodLatticeModuliClass J := by
  rfl

noncomputable def modularFullLevelPeriodLatticeModuliClass
    (x : ModularCurveShimura.ComplexShimuraPoints
      StandardModularFullLevelComplexReduction.fullLevel) :
    StandardModularEllipticLatticeModuli.PeriodLatticeModuli :=
  StandardModularPeriodLatticeQuotient.fullLevelPeriodLatticeModuliClass x

theorem modularFullLevelPeriodLatticeModuliClass_identityRepresentative
    (x : ModularCurveShimura.ComplexShimuraPoints
      StandardModularFullLevelComplexReduction.fullLevel) :
    modularFullLevelPeriodLatticeModuliClass x =
      modularHodgePeriodLatticeModuliClass
        (modularFullLevelIdentityRepresentative x) := by
  rfl

/-! The represented period lattice now supplies an actual short Weierstrass
equation and actual `℘`-points on it.  The nonzero discriminant theorem needed
to enter the elliptic-model moduli quotient remains the next analytic edge. -/
noncomputable def modularPeriodWeierstrassModel
    (J : ModularCurveShimura.HodgeDomain) : WeierstrassCurve ℂ :=
  StandardModularPeriodWeierstrass.model J

theorem modularPeriodWeierstrassModel_delta
    (J : ModularCurveShimura.HodgeDomain) :
    (modularPeriodWeierstrassModel J).Δ =
      (modularHodgePeriodPair J).g₂ ^ 3 - 27 * (modularHodgePeriodPair J).g₃ ^ 2 := by
  simpa [modularPeriodWeierstrassModel, modularHodgePeriodPair] using
    StandardModularPeriodWeierstrass.model_delta J

theorem modularPeriodWeierstrassModel_isElliptic_iff_delta_ne_zero
    (J : ModularCurveShimura.HodgeDomain) :
    (modularPeriodWeierstrassModel J).IsElliptic ↔
      (modularHodgePeriodPair J).g₂ ^ 3 -
          27 * (modularHodgePeriodPair J).g₃ ^ 2 ≠ 0 := by
  simpa [modularPeriodWeierstrassModel, modularHodgePeriodPair] using
    StandardModularPeriodWeierstrass.model_isElliptic_iff_delta_ne_zero J

/-- The represented first half-period gives one concrete simple root of the
associated cubic.  This is a local input toward, but not yet the full proof
of, nonvanishing of the lattice discriminant. -/
theorem modularPeriodPair_halfPeriod_cubic_root_simple
    (J : ModularCurveShimura.HodgeDomain) :
    12 * (PeriodPair.weierstrassP (modularHodgePeriodPair J)
      ((modularHodgePeriodPair J).ω₁ / 2)) ^ 2 -
        (modularHodgePeriodPair J).g₂ ≠ 0 := by
  simpa [modularHodgePeriodPair] using
    StandardModularPeriodWeierstrass.weierstrassP_halfPeriod_cubic_root_simple
      (StandardModularEllipticLattice.periodPair J)

theorem modularPeriodPair_halfPeriod_cubic_roots_simple
    (J : ModularCurveShimura.HodgeDomain) :
    (12 * (PeriodPair.weierstrassP (modularHodgePeriodPair J)
      ((modularHodgePeriodPair J).ω₁ / 2)) ^ 2 -
        (modularHodgePeriodPair J).g₂ ≠ 0) ∧
      (12 * (PeriodPair.weierstrassP (modularHodgePeriodPair J)
        ((modularHodgePeriodPair J).ω₂ / 2)) ^ 2 -
          (modularHodgePeriodPair J).g₂ ≠ 0) ∧
      (12 * (PeriodPair.weierstrassP (modularHodgePeriodPair J)
        (((modularHodgePeriodPair J).ω₁ + (modularHodgePeriodPair J).ω₂) / 2)) ^ 2 -
          (modularHodgePeriodPair J).g₂ ≠ 0) := by
  simpa [modularHodgePeriodPair] using
    StandardModularPeriodWeierstrass.weierstrassP_halfPeriod_cubic_roots_simple
      (StandardModularEllipticLattice.periodPair J)

/-! The exact represented consequence of a vanishing period discriminant is
now exposed at the production indices.  It reduces the remaining
nonvanishing theorem to genuine pairwise separation of the three represented
half-period branch values. -/
theorem modularPeriodPair_halfPeriod_values_eq_of_delta_eq_zero
    (J : ModularCurveShimura.HodgeDomain)
    (hΔ : (modularHodgePeriodPair J).g₂ ^ 3 -
        27 * (modularHodgePeriodPair J).g₃ ^ 2 = 0) :
    PeriodPair.weierstrassP (modularHodgePeriodPair J)
        ((modularHodgePeriodPair J).ω₁ / 2) =
        PeriodPair.weierstrassP (modularHodgePeriodPair J)
          ((modularHodgePeriodPair J).ω₂ / 2) ∧
      PeriodPair.weierstrassP (modularHodgePeriodPair J)
          ((modularHodgePeriodPair J).ω₁ / 2) =
        PeriodPair.weierstrassP (modularHodgePeriodPair J)
          (((modularHodgePeriodPair J).ω₁ +
            (modularHodgePeriodPair J).ω₂) / 2) := by
  simpa [modularHodgePeriodPair] using
    StandardModularPeriodWeierstrass.weierstrassP_halfPeriod_values_eq_of_delta_eq_zero
      (StandardModularEllipticLattice.periodPair J) hΔ

/-- The exact represented contrapositive: separation of the first two
half-period values proves the displayed lattice discriminant is nonzero.  The
separation theorem itself remains the open analytic Gate 3C dependency. -/
theorem modularPeriodPair_delta_ne_zero_of_halfPeriod_value_ne
    (J : ModularCurveShimura.HodgeDomain)
    (hsep : PeriodPair.weierstrassP (modularHodgePeriodPair J)
        ((modularHodgePeriodPair J).ω₁ / 2) ≠
      PeriodPair.weierstrassP (modularHodgePeriodPair J)
        ((modularHodgePeriodPair J).ω₂ / 2)) :
    (modularHodgePeriodPair J).g₂ ^ 3 -
        27 * (modularHodgePeriodPair J).g₃ ^ 2 ≠ 0 := by
  simpa [modularHodgePeriodPair] using
    StandardModularPeriodWeierstrass.weierstrassP_delta_ne_zero_of_halfPeriod_value_ne
      (StandardModularEllipticLattice.periodPair J) hsep

/-- The exact represented half-period points are pairwise distinct modulo the
period lattice.  This closes the elementary two-torsion indexing sub-obligation
but does not yet provide the missing separation of their `℘`-values. -/
theorem modularPeriodPair_halfPeriod_points_pairwise_distinct_mod_lattice
    (J : ModularCurveShimura.HodgeDomain) :
    (¬ ∃ l : (modularHodgePeriodPair J).lattice,
      (modularHodgePeriodPair J).ω₁ / 2 =
        (modularHodgePeriodPair J).ω₂ / 2 + l) ∧
    (¬ ∃ l : (modularHodgePeriodPair J).lattice,
      (modularHodgePeriodPair J).ω₁ / 2 =
        ((modularHodgePeriodPair J).ω₁ +
          (modularHodgePeriodPair J).ω₂) / 2 + l) ∧
    (¬ ∃ l : (modularHodgePeriodPair J).lattice,
      (modularHodgePeriodPair J).ω₂ / 2 =
        ((modularHodgePeriodPair J).ω₁ +
          (modularHodgePeriodPair J).ω₂) / 2 + l) := by
  simpa [modularHodgePeriodPair] using
    StandardModularPeriodWeierstrass.half_period_points_pairwise_distinct_mod_lattice
      (StandardModularEllipticLattice.periodPair J)

noncomputable def modularPeriodWeierstrassPoint
    (J : ModularCurveShimura.HodgeDomain) (z : ℂ) : ℂ × ℂ :=
  StandardModularPeriodWeierstrass.point J z

theorem modularPeriodWeierstrassPoint_on_model
    (J : ModularCurveShimura.HodgeDomain) (z : ℂ)
    (hz : z ∉ (modularHodgePeriodPair J).lattice) :
    (modularPeriodWeierstrassPoint J z).2 ^ 2 =
      (modularPeriodWeierstrassPoint J z).1 ^ 3 +
        (modularPeriodWeierstrassModel J).a₄ *
          (modularPeriodWeierstrassPoint J z).1 +
        (modularPeriodWeierstrassModel J).a₆ := by
  simpa [modularPeriodWeierstrassPoint, modularPeriodWeierstrassModel,
    modularHodgePeriodPair] using
    StandardModularPeriodWeierstrass.point_on_model J z hz

/-- The standard modular symplectic space has positive dimension. -/
theorem modularPositiveDimension (p : ℕ) (hp : p.Prime) :
    0 < Module.finrank ℚ (ModularCurveGoodLattice.space p hp).W :=
  StandardModularM1Nondegeneracy.positiveDimension p hp

/-- The standard modular cover has a genuine nonzero root subgroup. -/
noncomputable def modularNonemptyRootSystem :
    NonemptyRootSubgroupWitness modularGroup :=
  StandardModularM1Nondegeneracy.nonemptyRootSystem

/-- The standard modular symplectic representation is nontrivial. -/
theorem modularSymplecticRepresentation_nontrivial
    (p : ℕ) (hp : p.Prime) :
    ∃ g : modularGroup.Points ℚ,
      (ModularCurveGoodLattice.embedding p hp).f g ≠ 1 :=
  StandardModularM1Nondegeneracy.symplecticRepresentation_nontrivial p hp

/-! ## Indexed M1 assembly -/

open CategoryTheory AlgebraicGeometry
open ModularCurveLiteralSemantics

variable {p : ℕ} {hp : p.Prime}
variable (E : GoodEmbeddingBoundary.{0})
variable (B : ModelGeometryBoundary boundary)
variable (five_le_p : 5 ≤ p)
variable (corollary586 : VasiuCorollary586 E)
variable (reductiveZariskiClosureAtP :
  E.IsReductiveZariskiClosureWithRespectTo
    (ModularCurveGoodLattice.context p hp))
variable (standardDerivedCentralIsogeny :
  ModularCurveToricTarget.SGA3StandardSL2AdjointCentralIsogeny)
variable (baseModel : IntegralModelScheme (basePrime p hp).localRing)
variable (baseModel_isICM : B.IsIntegralCanonicalModel
  ModularCurveShimura.adjointGroup
  standardModularAdjointFiniteAdelicLevel
  (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp) baseModel)
variable (baseTower : FiniteLevelTower (basePrime p hp).localRing baseModel)
variable (coverModel : IntegralModelScheme (basePrime p hp).localRing)
variable (coverGenericToBaseModel : GenericToModelMap
  (B.genericShimuraVariety ModularCurveShimura.rationalGroup
    standardModularCoverFiniteAdelicLevel
    (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp)).carrier
  baseModel.carrier)
variable (coverNormalization : coverModel.carrier ⟶ baseModel.carrier)
variable (coverNormalization_over :
  coverNormalization ≫ baseModel.structureMorphism =
    coverModel.structureMorphism)
variable (coverNormalization_isNormalization :
  SchemeNormalization.IsNormalizationOfIn coverGenericToBaseModel.hom
    coverNormalization)
variable (coverModel_proEtale :
  ProEtale.IsVasiuProEtaleCover coverNormalization)
variable (coverModel_isICM : B.IsIntegralCanonicalModel
  ModularCurveShimura.rationalGroup
  standardModularCoverFiniteAdelicLevel
  (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp) coverModel)

/-- The canonical modular transfer carrier, with all proved group, integral
model, and adelic-level fields fixed.  Its arguments are exactly the remaining
model-geometry and source-theorem inputs. -/
noncomputable def modularTransferData :
    CorrectedPreabelianTransferData p hp boundary E B :=
  correctedPreabelianTransferData E B five_le_p corollary586
    reductiveZariskiClosureAtP standardDerivedCentralIsogeny baseModel
    baseModel_isICM baseTower coverModel coverGenericToBaseModel
    coverNormalization coverNormalization_over
    coverNormalization_isNormalization coverModel_proEtale coverModel_isICM

/-- Assemble the twelve proved modular M1 clauses at the exact objects sent
down the Target-M spine.  The only anti-vacuity inputs left are a nonconstant
base tower and nontriviality of the constructed Va3 transfer; the full Va3
source package remains explicit and is not repackaged as a conclusion. -/
noncomputable def modularHonestM1Witness
    (sourceData :
      Va3EffectiveGaloisComponentDescent.Va3Lemma623SourceData
        (modularTransferData E B five_le_p corollary586
          reductiveZariskiClosureAtP standardDerivedCentralIsogeny baseModel
          baseModel_isICM baseTower coverModel coverGenericToBaseModel
          coverNormalization coverNormalization_over
          coverNormalization_isNormalization
          coverModel_proEtale coverModel_isICM))
    (tower_nonconstant :
      (modularTransferData E B five_le_p corollary586
        reductiveZariskiClosureAtP standardDerivedCentralIsogeny baseModel
        baseModel_isICM baseTower coverModel coverGenericToBaseModel
        coverNormalization coverNormalization_over
        coverNormalization_isNormalization
        coverModel_proEtale coverModel_isICM).baseTower.IsNonconstant)
    (transfer_nontrivial : sourceData.HasNontrivialTransfer) :
    HonestM1Witness p hp
      (ActualShimuraDatum.ofCorrected
        (modularTransferData E B five_le_p corollary586
          reductiveZariskiClosureAtP standardDerivedCentralIsogeny baseModel
          baseModel_isICM baseTower coverModel coverGenericToBaseModel
          coverNormalization coverNormalization_over
          coverNormalization_isNormalization
          coverModel_proEtale coverModel_isICM).hodgeCover)
      E B where
  input := ActualTargetMSpineInput.ofCorrected _ sourceData
  positiveDimension := modularPositiveDimension p hp
  nonemptyRootSystem := modularNonemptyRootSystem
  symplecticRepresentation_nontrivial :=
    modularSymplecticRepresentation_nontrivial p hp
  coverPAdicLevel_isCompactOpen :=
    @modularCoverPAdicLevel_isCompactOpen p ⟨hp⟩
  adjointPAdicLevel_isCompactOpen :=
    @modularAdjointPAdicLevel_isCompactOpen p ⟨hp⟩
  targetPAdicLevel_isCompactOpen :=
    @modularTargetPAdicLevel_isCompactOpen p ⟨hp⟩
  coverAwayFromPLevel_isCompactOpen :=
    modularCoverAwayFromPLevel_isCompactOpen p hp
  adjointAwayFromPLevel_isCompactOpen :=
    modularAdjointAwayFromPLevel_isCompactOpen p hp
  targetAwayFromPLevel_isCompactOpen :=
    modularTargetAwayFromPLevel_isCompactOpen p hp
  coverFiniteAdelicLevel_isCompactOpen :=
    modularCoverFiniteAdelicLevel_isCompactOpen
  adjointFiniteAdelicLevel_isCompactOpen :=
    modularAdjointFiniteAdelicLevel_isCompactOpen
  targetFiniteAdelicLevel_isCompactOpen :=
    modularTargetFiniteAdelicLevel_isCompactOpen
  tower_nonconstant := tower_nonconstant
  transfer_nontrivial := transfer_nontrivial

end M1Production
end VasiuICM
