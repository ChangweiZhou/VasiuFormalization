import RequestProject.Concrete.RepresentedDirectProductTopology
import RequestProject.Vasiu.StandardModularGL2FiniteAdeleCompactness
import RequestProject.Vasiu.StandardModularToricTargetFiniteAdeleLevel

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-!
# Compactness of the integral toric-target finite-adelic level

An integral finite-adelic unit is represented by a pair of elements of the
compact product of local integer rings which are mutual inverses.  This closed
compact source maps continuously and surjectively onto the integral
`G_m(A_f)` subgroup.

The represented-point equivalence

`(GL_2 x G_m)(A_f) = GL_2(A_f) x G_m(A_f)`

is a homeomorphism for evaluation topologies.  The toric target level is its
inverse image of the product of the two integral subgroups, so compactness of
the `GL_2` and `G_m` factors gives compactness of the target level.  Combining
this with the existing openness theorem makes the target level compact open.
-/

open IsDedekindDomain

namespace VasiuICM
namespace MultiplicativeFiniteAdeleCompactness

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable local instance localContinuousAdd
    (v : HeightOneSpectrum ℤ) :
    ContinuousAdd (v.adicCompletionIntegers ℚ) :=
  ⟨((continuous_subtype_val.comp continuous_fst).add
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

noncomputable local instance localContinuousMul
    (v : HeightOneSpectrum ℤ) :
    ContinuousMul (v.adicCompletionIntegers ℚ) :=
  ⟨((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

noncomputable abbrev integralRingHom :=
  GeneralLinearTwoFiniteAdeleCompactness.integralRingHom

/-- Pairs of integral finite adeles which are mutual inverses. -/
def unitPairSet :
    Set (RationalFiniteAdeleIntegralProduct ×
      RationalFiniteAdeleIntegralProduct) :=
  {z | z.1 * z.2 = 1 ∧ z.2 * z.1 = 1}

theorem unitPairSet_isClosed : IsClosed unitPairSet := by
  rw [unitPairSet, Set.setOf_and]
  apply IsClosed.inter
  · exact isClosed_eq (continuous_fst.mul continuous_snd) continuous_const
  · exact isClosed_eq (continuous_snd.mul continuous_fst) continuous_const

noncomputable def UnitPairs := unitPairSet

noncomputable local instance : CompactSpace UnitPairs := by
  exact isCompact_iff_compactSpace.mp unitPairSet_isClosed.isCompact

/-- The finite-adelic unit determined by an integral inverse pair. -/
noncomputable def unitPairUnit
    (z : UnitPairs) : RationalFiniteAdeleRingˣ :=
  { val := integralRingHom z.1.1
    inv := integralRingHom z.1.2
    val_inv := by
      rw [← map_mul, z.2.1, map_one]
    inv_val := by
      rw [← map_mul, z.2.2, map_one] }

/-- Evaluation of Laurent polynomials at an integral inverse pair. -/
noncomputable def unitPairAlgHom
    (z : UnitPairs) :
    LaurentPolynomial ℚ →ₐ[ℚ] RationalFiniteAdeleRing where
  toRingHom := LaurentPolynomial.eval₂
    (algebraMap ℚ RationalFiniteAdeleRing) (unitPairUnit z)
  commutes' r :=
    LaurentPolynomial.eval₂_C
      (algebraMap ℚ RationalFiniteAdeleRing) (unitPairUnit z) r

/-- The represented `G_m(A_f)` point determined by an integral inverse pair. -/
noncomputable def unitPairPoint
    (z : UnitPairs) :
    MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing :=
  AffineGroupHopf.Points.ofAlgHom (unitPairAlgHom z)

theorem unitPairPoint_T (z : UnitPairs) (n : ℤ) :
    unitPairPoint z (LaurentPolynomial.T n) =
      ((unitPairUnit z) ^ n).val := by
  exact LaurentPolynomial.eval₂_T
    (algebraMap ℚ RationalFiniteAdeleRing) (unitPairUnit z) n

theorem unitPairFirst_continuous :
    Continuous (fun z : UnitPairs => integralRingHom z.1.1) :=
  rationalFiniteAdeleIntegralMap_isOpenEmbedding.continuous.comp
    (continuous_fst.comp continuous_subtype_val)

theorem unitPairSecond_continuous :
    Continuous (fun z : UnitPairs => integralRingHom z.1.2) :=
  rationalFiniteAdeleIntegralMap_isOpenEmbedding.continuous.comp
    (continuous_snd.comp continuous_subtype_val)

theorem unitPair_zpow_continuous (n : ℤ) :
    Continuous (fun z : UnitPairs => ((unitPairUnit z) ^ n).val) := by
  cases n with
  | ofNat n =>
      simpa [unitPairUnit] using! unitPairFirst_continuous.pow n
  | negSucc n =>
      simpa [unitPairUnit, zpow_negSucc] using!
        unitPairSecond_continuous.pow (n + 1)

theorem unitPairPoint_eval_continuous (x : LaurentPolynomial ℚ) :
    Continuous (fun z : UnitPairs => unitPairPoint z x) := by
  induction x using LaurentPolynomial.induction_on' with
  | add x y hx hy =>
      convert hx.add hy using 1
      funext z
      exact map_add (AffineGroupHopf.Points.toAlgHom (unitPairPoint z)) x y
  | C_mul_T n a =>
      have h := (continuous_const : Continuous
        (fun _ : UnitPairs =>
          algebraMap ℚ RationalFiniteAdeleRing a)).mul
        (unitPair_zpow_continuous n)
      convert h using 1
      funext z
      change unitPairAlgHom z
          (LaurentPolynomial.C a * LaurentPolynomial.T n) = _
      rw [map_mul]
      change
        LaurentPolynomial.eval₂ (algebraMap ℚ RationalFiniteAdeleRing)
            (unitPairUnit z) (LaurentPolynomial.C a) *
          LaurentPolynomial.eval₂ (algebraMap ℚ RationalFiniteAdeleRing)
            (unitPairUnit z) (LaurentPolynomial.T n) = _
      rw [LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T]
      rfl

theorem unitPairPoint_continuous :
    @Continuous UnitPairs
      (MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing)
      _ multiplicativeFiniteAdelePointTopology unitPairPoint := by
  rw [continuous_induced_rng]
  exact continuous_pi fun x => unitPairPoint_eval_continuous x

theorem unitPairPoint_T_one (z : UnitPairs) :
    unitPairPoint z (LaurentPolynomial.T 1) =
      integralRingHom z.1.1 := by
  simpa [unitPairUnit] using! unitPairPoint_T z 1

theorem unitPairPoint_T_neg_one (z : UnitPairs) :
    unitPairPoint z (LaurentPolynomial.T (-1)) =
      integralRingHom z.1.2 := by
  simpa [unitPairUnit] using! unitPairPoint_T z (-1)

theorem unitPairPoint_mem (z : UnitPairs) :
    multiplicativeFiniteAdeleIntegral (unitPairPoint z) :=
  ⟨⟨z.1.1, (unitPairPoint_T_one z).symm⟩,
    ⟨z.1.2, (unitPairPoint_T_neg_one z).symm⟩⟩

/-- Every integral represented `G_m(A_f)` point comes from an integral inverse
pair. -/
theorem unitPairPoint_surjective
    (g : MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing)
    (hg : multiplicativeFiniteAdeleIntegral g) :
    ∃ z : UnitPairs, unitPairPoint z = g := by
  obtain ⟨a, ha⟩ := hg.1
  obtain ⟨b, hb⟩ := hg.2
  change integralRingHom a = g (LaurentPolynomial.T 1) at ha
  change integralRingHom b = g (LaurentPolynomial.T (-1)) at hb
  have hginv :
      g (LaurentPolynomial.T 1) * g (LaurentPolynomial.T (-1)) = 1 := by
    calc
      g (LaurentPolynomial.T 1) * g (LaurentPolynomial.T (-1)) =
          g (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) :=
        (map_mul (AffineGroupHopf.Points.toAlgHom g) _ _).symm
      _ = g (LaurentPolynomial.T (1 + (-1))) := by
        rw [LaurentPolynomial.T_add]
      _ = 1 := by
        norm_num
        exact map_one (AffineGroupHopf.Points.toAlgHom g)
  have hab : a * b = 1 := by
    apply GeneralLinearTwoFiniteAdeleCompactness.integralRingHom_injective
    calc
      integralRingHom (a * b) =
          integralRingHom a * integralRingHom b :=
        map_mul integralRingHom a b
      _ = g (LaurentPolynomial.T 1) * g (LaurentPolynomial.T (-1)) := by
        rw [ha, hb]
      _ = 1 := hginv
      _ = integralRingHom 1 := (map_one integralRingHom).symm
  have hba : b * a = 1 := by simpa [mul_comm] using! hab
  let z : UnitPairs := ⟨(a, b), hab, hba⟩
  refine ⟨z, ?_⟩
  apply AffineGroupHopf.Points.ext
  intro x
  induction x using LaurentPolynomial.induction_on' with
  | add x y hx hy =>
      calc
        unitPairPoint z (x + y) =
            unitPairPoint z x + unitPairPoint z y :=
          map_add (AffineGroupHopf.Points.toAlgHom (unitPairPoint z)) x y
        _ = g x + g y := by rw [hx, hy]
        _ = g (x + y) :=
          (map_add (AffineGroupHopf.Points.toAlgHom g) x y).symm
  | C_mul_T n c =>
      have hC : unitPairPoint z (LaurentPolynomial.C c) =
          g (LaurentPolynomial.C c) := by
        rw [LaurentPolynomial.C_eq_algebraMap]
        exact ((AffineGroupHopf.Points.toAlgHom
          (unitPairPoint z)).commutes c).trans
          ((AffineGroupHopf.Points.toAlgHom g).commutes c).symm
      have hT : unitPairPoint z (LaurentPolynomial.T n) =
          g (LaurentPolynomial.T n) := by
        cases n with
        | ofNat n =>
            have hpow : LaurentPolynomial.T (Int.ofNat n) =
                (LaurentPolynomial.T 1 : LaurentPolynomial ℚ) ^ n := by
              rw [LaurentPolynomial.T_pow]
              congr
              simp
            calc
              unitPairPoint z (LaurentPolynomial.T (Int.ofNat n)) =
                  unitPairPoint z (LaurentPolynomial.T 1 ^ n) :=
                congrArg (unitPairPoint z) hpow
              _ = unitPairPoint z (LaurentPolynomial.T 1) ^ n :=
                map_pow (AffineGroupHopf.Points.toAlgHom
                  (unitPairPoint z)) _ n
              _ = g (LaurentPolynomial.T 1) ^ n := by
                rw [unitPairPoint_T_one, ha]
              _ = g (LaurentPolynomial.T 1 ^ n) :=
                (map_pow (AffineGroupHopf.Points.toAlgHom g) _ n).symm
              _ = g (LaurentPolynomial.T (Int.ofNat n)) :=
                congrArg g hpow.symm
        | negSucc n =>
            have hpow : LaurentPolynomial.T (Int.negSucc n) =
                (LaurentPolynomial.T (-1) : LaurentPolynomial ℚ) ^ (n + 1) := by
              rw [LaurentPolynomial.T_pow]
              congr
              simp
            calc
              unitPairPoint z (LaurentPolynomial.T (Int.negSucc n)) =
                  unitPairPoint z (LaurentPolynomial.T (-1) ^ (n + 1)) :=
                congrArg (unitPairPoint z) hpow
              _ = unitPairPoint z (LaurentPolynomial.T (-1)) ^ (n + 1) :=
                map_pow (AffineGroupHopf.Points.toAlgHom
                  (unitPairPoint z)) _ (n + 1)
              _ = g (LaurentPolynomial.T (-1)) ^ (n + 1) := by
                rw [unitPairPoint_T_neg_one, hb]
              _ = g (LaurentPolynomial.T (-1) ^ (n + 1)) :=
                (map_pow (AffineGroupHopf.Points.toAlgHom g) _ (n + 1)).symm
              _ = g (LaurentPolynomial.T (Int.negSucc n)) :=
                congrArg g hpow.symm
      calc
        unitPairPoint z
            (LaurentPolynomial.C c * LaurentPolynomial.T n) =
            unitPairPoint z (LaurentPolynomial.C c) *
              unitPairPoint z (LaurentPolynomial.T n) :=
          map_mul (AffineGroupHopf.Points.toAlgHom
            (unitPairPoint z)) _ _
        _ = g (LaurentPolynomial.C c) * g (LaurentPolynomial.T n) := by
          rw [hC, hT]
        _ = g (LaurentPolynomial.C c * LaurentPolynomial.T n) :=
          (map_mul (AffineGroupHopf.Points.toAlgHom g) _ _).symm

theorem unitPairPoint_range :
    Set.range unitPairPoint =
      (multiplicativeFiniteAdeleIntegralSubgroup :
        Set (MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing)) := by
  ext g
  constructor
  · rintro ⟨z, rfl⟩
    exact unitPairPoint_mem z
  · intro hg
    exact unitPairPoint_surjective g hg

theorem level_isCompact :
    @IsCompact
      (MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing)
      multiplicativeFiniteAdelePointTopology
      (multiplicativeFiniteAdeleIntegralSubgroup :
        Set (MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing)) := by
  letI : TopologicalSpace
      (MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing) :=
    multiplicativeFiniteAdelePointTopology
  rw [← unitPairPoint_range]
  simpa only [Set.image_univ] using!
    (isCompact_univ.image unitPairPoint_continuous)

end MultiplicativeFiniteAdeleCompactness

/-- The integral represented `G_m(A_f)` subgroup is compact. -/
theorem multiplicativeFiniteAdeleIntegralSubgroup_isCompact :
    @IsCompact
      (MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing)
      multiplicativeFiniteAdelePointTopology
      (multiplicativeFiniteAdeleIntegralSubgroup :
        Set (MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing)) :=
  MultiplicativeFiniteAdeleCompactness.level_isCompact

/-- The integral represented `(GL_2 x G_m)(A_f)` subgroup is compact. -/
theorem toricTargetFiniteAdeleIntegralSubgroup_isCompact :
    @IsCompact
      (ModularCurveToricTarget.group.Points RationalFiniteAdeleRing)
      toricTargetFiniteAdelePointTopology
      (toricTargetFiniteAdeleIntegralSubgroup :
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
  let e : ModularCurveToricTarget.group.Points RationalFiniteAdeleRing ≃ₜ
      ModularCurveShimura.rationalGroup.Points RationalFiniteAdeleRing ×
        MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing :=
    AffineGroupHopf.pointsDirectProductHomeomorph_evaluationTopology
      (G := ModularCurveShimura.rationalGroup)
      (H := MultiplicativeFiniteAdeleGroup)
      (A := RationalFiniteAdeleRing)
  have hset :
      (toricTargetFiniteAdeleIntegralSubgroup :
          Set (ModularCurveToricTarget.group.Points RationalFiniteAdeleRing)) =
        e ⁻¹' ((generalLinearTwoFiniteAdeleIntegralLevel :
            Set (ModularCurveShimura.rationalGroup.Points
              RationalFiniteAdeleRing)) ×ˢ
          (multiplicativeFiniteAdeleIntegralSubgroup :
            Set (MultiplicativeFiniteAdeleGroup.Points
              RationalFiniteAdeleRing))) := by
    ext g
    change
      (AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing)
            ModularCurveToricTarget.toCover g ∈
          generalLinearTwoFiniteAdeleIntegralLevel ∧
        AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing)
            ModularCurveToricTarget.toTorus g ∈
          multiplicativeFiniteAdeleIntegralSubgroup) ↔
      ((e g).1 ∈ generalLinearTwoFiniteAdeleIntegralLevel ∧
        (e g).2 ∈ multiplicativeFiniteAdeleIntegralSubgroup)
    rfl
  rw [hset]
  exact e.isCompact_preimage.mpr
    (generalLinearTwoFiniteAdeleIntegralLevel_isCompact.prod
      multiplicativeFiniteAdeleIntegralSubgroup_isCompact)

/-- The packaged toric target finite-adelic level is compact open. -/
theorem toricTargetFiniteAdelicLevel_isCompactOpen :
    FiniteAdelicLevel.IsCompactOpen toricTargetFiniteAdelicLevel :=
  ⟨toricTargetFiniteAdeleIntegralSubgroup_isCompact,
    toricTargetFiniteAdelicLevel_isOpen⟩

end VasiuICM

#print axioms VasiuICM.MultiplicativeFiniteAdeleCompactness.unitPairPoint_continuous

#print axioms VasiuICM.multiplicativeFiniteAdeleIntegralSubgroup_isCompact

#print axioms VasiuICM.toricTargetFiniteAdeleIntegralSubgroup_isCompact

#print axioms VasiuICM.toricTargetFiniteAdelicLevel_isCompactOpen
