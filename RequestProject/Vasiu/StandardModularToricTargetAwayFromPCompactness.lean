import RequestProject.Concrete.RepresentedDirectProductTopology
import RequestProject.Vasiu.StandardModularGL2AwayFromPCompactness
import RequestProject.Vasiu.StandardModularToricTargetAwayFromPLevel

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-!
# Compactness of the integral toric-target away-from-p level

An integral away-from-`p` unit is represented by a pair of elements of the
compact product of local integer rings which are mutual inverses.  This closed
compact source maps continuously and surjectively onto the integral
`G_m(A_f^p)` subgroup.

The represented-point equivalence

`(GL_2 x G_m)(A_f^p) = GL_2(A_f^p) x G_m(A_f^p)`

is a homeomorphism for evaluation topologies.  The toric target level is its
inverse image of the product of the two integral subgroups, so compactness of
the `GL_2` and `G_m` factors gives compactness of the target level.  Combining
this with the existing openness theorem makes the target level compact open.
-/

open IsDedekindDomain

namespace VasiuICM
namespace MultiplicativeAwayFromPCompactness

variable {ell : ℕ} {hell : ell.Prime}

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable local instance localContinuousAdd
    (v : RationalAwayFromPPlaces ell) :
    ContinuousAdd (v.1.adicCompletionIntegers ℚ) :=
  ⟨((continuous_subtype_val.comp continuous_fst).add
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

noncomputable local instance localContinuousMul
    (v : RationalAwayFromPPlaces ell) :
    ContinuousMul (v.1.adicCompletionIntegers ℚ) :=
  ⟨((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

noncomputable abbrev integralRingHom :=
  GeneralLinearTwoAwayFromPCompactness.integralRingHom
    (ell := ell) (hell := hell)

/-- Pairs of integral finite adeles which are mutual inverses. -/
def unitPairSet :
    Set ((RationalAwayFromPIntegralProduct ell) ×
      (RationalAwayFromPIntegralProduct ell)) :=
  {z | z.1 * z.2 = 1 ∧ z.2 * z.1 = 1}

theorem unitPairSet_isClosed : IsClosed (unitPairSet (ell := ell)) := by
  rw [unitPairSet, Set.setOf_and]
  apply IsClosed.inter
  · exact isClosed_eq (continuous_fst.mul continuous_snd) continuous_const
  · exact isClosed_eq (continuous_snd.mul continuous_fst) continuous_const

noncomputable def UnitPairs := (unitPairSet (ell := ell))

noncomputable local instance : CompactSpace (UnitPairs (ell := ell)) := by
  exact isCompact_iff_compactSpace.mp
    (unitPairSet_isClosed (ell := ell)).isCompact

/-- The away-from-`p` adelic unit determined by an integral inverse pair. -/
noncomputable def unitPairUnit
    (z : (UnitPairs (ell := ell))) : (RationalAwayFromPAdeleRing ell hell)ˣ :=
  { val := (integralRingHom (ell := ell) (hell := hell)) z.1.1
    inv := (integralRingHom (ell := ell) (hell := hell)) z.1.2
    val_inv := by
      rw [← map_mul, z.2.1, map_one]
    inv_val := by
      rw [← map_mul, z.2.2, map_one] }

/-- Evaluation of Laurent polynomials at an integral inverse pair. -/
noncomputable def unitPairAlgHom
    (z : (UnitPairs (ell := ell))) :
    LaurentPolynomial ℚ →ₐ[ℚ] (RationalAwayFromPAdeleRing ell hell) where
  toRingHom := LaurentPolynomial.eval₂
    (algebraMap ℚ (RationalAwayFromPAdeleRing ell hell)) (unitPairUnit (ell := ell) (hell := hell) z)
  commutes' r :=
    LaurentPolynomial.eval₂_C
      (algebraMap ℚ (RationalAwayFromPAdeleRing ell hell)) (unitPairUnit (ell := ell) (hell := hell) z) r

/-- The represented `G_m(A_f^p)` point determined by an integral inverse pair. -/
noncomputable def unitPairPoint
    (z : (UnitPairs (ell := ell))) :
    MultiplicativeAwayFromPGroup.Points (RationalAwayFromPAdeleRing ell hell) :=
  AffineGroupHopf.Points.ofAlgHom (unitPairAlgHom (ell := ell) (hell := hell) z)

theorem unitPairPoint_T (z : (UnitPairs (ell := ell))) (n : ℤ) :
    unitPairPoint (ell := ell) (hell := hell) z (LaurentPolynomial.T n) =
      ((unitPairUnit (ell := ell) (hell := hell) z) ^ n).val := by
  exact LaurentPolynomial.eval₂_T
    (algebraMap ℚ (RationalAwayFromPAdeleRing ell hell)) (unitPairUnit (ell := ell) (hell := hell) z) n

theorem unitPairFirst_continuous :
    Continuous (fun z : (UnitPairs (ell := ell)) => (integralRingHom (ell := ell) (hell := hell)) z.1.1) :=
  (rationalAwayFromPIntegralMap_isOpenEmbedding ell hell).continuous.comp
    (continuous_fst.comp continuous_subtype_val)

theorem unitPairSecond_continuous :
    Continuous (fun z : (UnitPairs (ell := ell)) => (integralRingHom (ell := ell) (hell := hell)) z.1.2) :=
  (rationalAwayFromPIntegralMap_isOpenEmbedding ell hell).continuous.comp
    (continuous_snd.comp continuous_subtype_val)

theorem unitPair_zpow_continuous (n : ℤ) :
    Continuous (fun z : (UnitPairs (ell := ell)) => ((unitPairUnit (ell := ell) (hell := hell) z) ^ n).val) := by
  cases n with
  | ofNat n =>
      simpa [unitPairUnit] using! unitPairFirst_continuous.pow n
  | negSucc n =>
      simpa [unitPairUnit, zpow_negSucc] using!
        unitPairSecond_continuous.pow (n + 1)

theorem unitPairPoint_eval_continuous (x : LaurentPolynomial ℚ) :
    Continuous (fun z : (UnitPairs (ell := ell)) => unitPairPoint (ell := ell) (hell := hell) z x) := by
  induction x using LaurentPolynomial.induction_on' with
  | add x y hx hy =>
      convert hx.add hy using 1
      funext z
      exact map_add (AffineGroupHopf.Points.toAlgHom (unitPairPoint (ell := ell) (hell := hell) z)) x y
  | C_mul_T n a =>
      have h := (continuous_const : Continuous
        (fun _ : (UnitPairs (ell := ell)) =>
          algebraMap ℚ (RationalAwayFromPAdeleRing ell hell) a)).mul
        (unitPair_zpow_continuous n)
      convert h using 1
      funext z
      change unitPairAlgHom (ell := ell) (hell := hell) z
          (LaurentPolynomial.C a * LaurentPolynomial.T n) = _
      rw [map_mul]
      change
        LaurentPolynomial.eval₂ (algebraMap ℚ (RationalAwayFromPAdeleRing ell hell))
            (unitPairUnit (ell := ell) (hell := hell) z) (LaurentPolynomial.C a) *
          LaurentPolynomial.eval₂ (algebraMap ℚ (RationalAwayFromPAdeleRing ell hell))
            (unitPairUnit (ell := ell) (hell := hell) z) (LaurentPolynomial.T n) = _
      rw [LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T]
      rfl

theorem unitPairPoint_continuous :
    @Continuous (UnitPairs (ell := ell))
      (MultiplicativeAwayFromPGroup.Points (RationalAwayFromPAdeleRing ell hell))
      _ (multiplicativeAwayFromPPointTopology (p := ell) (hp := hell))
      (unitPairPoint (ell := ell) (hell := hell)) := by
  rw [continuous_induced_rng]
  exact continuous_pi fun x => unitPairPoint_eval_continuous x

theorem unitPairPoint_T_one (z : (UnitPairs (ell := ell))) :
    unitPairPoint (ell := ell) (hell := hell) z (LaurentPolynomial.T 1) =
      (integralRingHom (ell := ell) (hell := hell)) z.1.1 := by
  simpa [unitPairUnit] using! unitPairPoint_T z 1

theorem unitPairPoint_T_neg_one (z : (UnitPairs (ell := ell))) :
    unitPairPoint (ell := ell) (hell := hell) z (LaurentPolynomial.T (-1)) =
      (integralRingHom (ell := ell) (hell := hell)) z.1.2 := by
  simpa [unitPairUnit] using! unitPairPoint_T z (-1)

theorem unitPairPoint_mem (z : (UnitPairs (ell := ell))) :
    (multiplicativeAwayFromPIntegral (p := ell) (hp := hell)) (unitPairPoint (ell := ell) (hell := hell) z) :=
  ⟨⟨z.1.1, (unitPairPoint_T_one z).symm⟩,
    ⟨z.1.2, (unitPairPoint_T_neg_one z).symm⟩⟩

/-- Every integral represented `G_m(A_f^p)` point comes from an integral inverse
pair. -/
theorem unitPairPoint_surjective
    (g : MultiplicativeAwayFromPGroup.Points (RationalAwayFromPAdeleRing ell hell))
    (hg : (multiplicativeAwayFromPIntegral (p := ell) (hp := hell)) g) :
    ∃ z : (UnitPairs (ell := ell)), unitPairPoint (ell := ell) (hell := hell) z = g := by
  obtain ⟨a, ha⟩ := hg.1
  obtain ⟨b, hb⟩ := hg.2
  change (integralRingHom (ell := ell) (hell := hell)) a = g (LaurentPolynomial.T 1) at ha
  change (integralRingHom (ell := ell) (hell := hell)) b = g (LaurentPolynomial.T (-1)) at hb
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
    apply GeneralLinearTwoAwayFromPCompactness.integralRingHom_injective
      (ell := ell) (hell := hell)
    calc
      (integralRingHom (ell := ell) (hell := hell)) (a * b) =
          (integralRingHom (ell := ell) (hell := hell)) a * (integralRingHom (ell := ell) (hell := hell)) b :=
        map_mul (integralRingHom (ell := ell) (hell := hell)) a b
      _ = g (LaurentPolynomial.T 1) * g (LaurentPolynomial.T (-1)) := by
        rw [ha, hb]
      _ = 1 := hginv
      _ = (integralRingHom (ell := ell) (hell := hell)) 1 := (map_one (integralRingHom (ell := ell) (hell := hell))).symm
  have hba : b * a = 1 := by simpa [mul_comm] using! hab
  let z : (UnitPairs (ell := ell)) := ⟨(a, b), hab, hba⟩
  refine ⟨z, ?_⟩
  apply AffineGroupHopf.Points.ext
  intro x
  induction x using LaurentPolynomial.induction_on' with
  | add x y hx hy =>
      calc
        unitPairPoint (ell := ell) (hell := hell) z (x + y) =
            unitPairPoint (ell := ell) (hell := hell) z x + unitPairPoint (ell := ell) (hell := hell) z y :=
          map_add (AffineGroupHopf.Points.toAlgHom (unitPairPoint (ell := ell) (hell := hell) z)) x y
        _ = g x + g y := by rw [hx, hy]
        _ = g (x + y) :=
          (map_add (AffineGroupHopf.Points.toAlgHom g) x y).symm
  | C_mul_T n c =>
      have hC : unitPairPoint (ell := ell) (hell := hell) z (LaurentPolynomial.C c) =
          g (LaurentPolynomial.C c) := by
        rw [LaurentPolynomial.C_eq_algebraMap]
        exact ((AffineGroupHopf.Points.toAlgHom
          (unitPairPoint (ell := ell) (hell := hell) z)).commutes c).trans
          ((AffineGroupHopf.Points.toAlgHom g).commutes c).symm
      have hT : unitPairPoint (ell := ell) (hell := hell) z (LaurentPolynomial.T n) =
          g (LaurentPolynomial.T n) := by
        cases n with
        | ofNat n =>
            have hpow : LaurentPolynomial.T (Int.ofNat n) =
                (LaurentPolynomial.T 1 : LaurentPolynomial ℚ) ^ n := by
              rw [LaurentPolynomial.T_pow]
              congr
              simp
            calc
              unitPairPoint (ell := ell) (hell := hell) z (LaurentPolynomial.T (Int.ofNat n)) =
                  unitPairPoint (ell := ell) (hell := hell) z (LaurentPolynomial.T 1 ^ n) :=
                congrArg (unitPairPoint (ell := ell) (hell := hell) z) hpow
              _ = unitPairPoint (ell := ell) (hell := hell) z (LaurentPolynomial.T 1) ^ n :=
                map_pow (AffineGroupHopf.Points.toAlgHom
                  (unitPairPoint (ell := ell) (hell := hell) z)) _ n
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
              unitPairPoint (ell := ell) (hell := hell) z (LaurentPolynomial.T (Int.negSucc n)) =
                  unitPairPoint (ell := ell) (hell := hell) z (LaurentPolynomial.T (-1) ^ (n + 1)) :=
                congrArg (unitPairPoint (ell := ell) (hell := hell) z) hpow
              _ = unitPairPoint (ell := ell) (hell := hell) z (LaurentPolynomial.T (-1)) ^ (n + 1) :=
                map_pow (AffineGroupHopf.Points.toAlgHom
                  (unitPairPoint (ell := ell) (hell := hell) z)) _ (n + 1)
              _ = g (LaurentPolynomial.T (-1)) ^ (n + 1) := by
                rw [unitPairPoint_T_neg_one, hb]
              _ = g (LaurentPolynomial.T (-1) ^ (n + 1)) :=
                (map_pow (AffineGroupHopf.Points.toAlgHom g) _ (n + 1)).symm
              _ = g (LaurentPolynomial.T (Int.negSucc n)) :=
                congrArg g hpow.symm
      calc
        unitPairPoint (ell := ell) (hell := hell) z
            (LaurentPolynomial.C c * LaurentPolynomial.T n) =
            unitPairPoint (ell := ell) (hell := hell) z (LaurentPolynomial.C c) *
              unitPairPoint (ell := ell) (hell := hell) z (LaurentPolynomial.T n) :=
          map_mul (AffineGroupHopf.Points.toAlgHom
            (unitPairPoint (ell := ell) (hell := hell) z)) _ _
        _ = g (LaurentPolynomial.C c) * g (LaurentPolynomial.T n) := by
          rw [hC, hT]
        _ = g (LaurentPolynomial.C c * LaurentPolynomial.T n) :=
          (map_mul (AffineGroupHopf.Points.toAlgHom g) _ _).symm

theorem unitPairPoint_range :
    Set.range (unitPairPoint (ell := ell) (hell := hell)) =
      ((multiplicativeAwayFromPIntegralSubgroup (p := ell) (hp := hell)) :
        Set (MultiplicativeAwayFromPGroup.Points (RationalAwayFromPAdeleRing ell hell))) := by
  ext g
  constructor
  · rintro ⟨z, rfl⟩
    exact unitPairPoint_mem z
  · intro hg
    exact unitPairPoint_surjective g hg

theorem level_isCompact :
    @IsCompact
      (MultiplicativeAwayFromPGroup.Points (RationalAwayFromPAdeleRing ell hell))
      (multiplicativeAwayFromPPointTopology (p := ell) (hp := hell))
      ((multiplicativeAwayFromPIntegralSubgroup (p := ell) (hp := hell)) :
        Set (MultiplicativeAwayFromPGroup.Points (RationalAwayFromPAdeleRing ell hell))) := by
  letI : TopologicalSpace
      (MultiplicativeAwayFromPGroup.Points (RationalAwayFromPAdeleRing ell hell)) :=
    (multiplicativeAwayFromPPointTopology (p := ell) (hp := hell))
  rw [← unitPairPoint_range]
  simpa only [Set.image_univ] using!
    (isCompact_univ.image unitPairPoint_continuous)

end MultiplicativeAwayFromPCompactness

variable {ell : ℕ} {hell : ell.Prime}

/-- The integral represented `G_m(A_f^p)` subgroup is compact. -/
theorem multiplicativeAwayFromPIntegralSubgroup_isCompact :
    @IsCompact
      (MultiplicativeAwayFromPGroup.Points (RationalAwayFromPAdeleRing ell hell))
      (multiplicativeAwayFromPPointTopology (p := ell) (hp := hell))
      ((multiplicativeAwayFromPIntegralSubgroup (p := ell) (hp := hell)) :
        Set (MultiplicativeAwayFromPGroup.Points (RationalAwayFromPAdeleRing ell hell))) :=
  MultiplicativeAwayFromPCompactness.level_isCompact
    (ell := ell) (hell := hell)

/-- The integral represented `(GL_2 x G_m)(A_f^p)` subgroup is compact. -/
theorem toricTargetAwayFromPIntegralSubgroup_isCompact :
    @IsCompact
      (ModularCurveToricTarget.group.Points (RationalAwayFromPAdeleRing ell hell))
      (toricTargetAwayFromPPointTopology (p := ell) (hp := hell))
      ((toricTargetAwayFromPIntegralSubgroup (p := ell) (hp := hell)) :
        Set (ModularCurveToricTarget.group.Points (RationalAwayFromPAdeleRing ell hell))) := by
  letI : TopologicalSpace
      (ModularCurveToricTarget.group.Points (RationalAwayFromPAdeleRing ell hell)) :=
    (toricTargetAwayFromPPointTopology (p := ell) (hp := hell))
  letI : TopologicalSpace
      (ModularCurveShimura.rationalGroup.Points (RationalAwayFromPAdeleRing ell hell)) :=
    (generalLinearTwoAwayFromPPointTopology (q := ell) (hq := hell))
  letI : TopologicalSpace
      (MultiplicativeAwayFromPGroup.Points (RationalAwayFromPAdeleRing ell hell)) :=
    (multiplicativeAwayFromPPointTopology (p := ell) (hp := hell))
  let e : ModularCurveToricTarget.group.Points (RationalAwayFromPAdeleRing ell hell) ≃ₜ
      ModularCurveShimura.rationalGroup.Points (RationalAwayFromPAdeleRing ell hell) ×
        MultiplicativeAwayFromPGroup.Points (RationalAwayFromPAdeleRing ell hell) :=
    AffineGroupHopf.pointsDirectProductHomeomorph_evaluationTopology
      (G := ModularCurveShimura.rationalGroup)
      (H := MultiplicativeAwayFromPGroup)
      (A := (RationalAwayFromPAdeleRing ell hell))
  have hset :
      ((toricTargetAwayFromPIntegralSubgroup (p := ell) (hp := hell)) :
          Set (ModularCurveToricTarget.group.Points (RationalAwayFromPAdeleRing ell hell))) =
        e ⁻¹' (((generalLinearTwoAwayFromPIntegralLevel (q := ell) (hq := hell)) :
            Set (ModularCurveShimura.rationalGroup.Points
              (RationalAwayFromPAdeleRing ell hell))) ×ˢ
          ((multiplicativeAwayFromPIntegralSubgroup (p := ell) (hp := hell)) :
            Set (MultiplicativeAwayFromPGroup.Points
              (RationalAwayFromPAdeleRing ell hell)))) := by
    ext g
    change
      (AffineGroupHopf.Hom.pointsMap (A := (RationalAwayFromPAdeleRing ell hell))
            ModularCurveToricTarget.toCover g ∈
          (generalLinearTwoAwayFromPIntegralLevel (q := ell) (hq := hell)) ∧
        AffineGroupHopf.Hom.pointsMap (A := (RationalAwayFromPAdeleRing ell hell))
            ModularCurveToricTarget.toTorus g ∈
          (multiplicativeAwayFromPIntegralSubgroup (p := ell) (hp := hell))) ↔
      ((e g).1 ∈ (generalLinearTwoAwayFromPIntegralLevel (q := ell) (hq := hell)) ∧
        (e g).2 ∈ (multiplicativeAwayFromPIntegralSubgroup (p := ell) (hp := hell)))
    rfl
  rw [hset]
  exact e.isCompact_preimage.mpr
    ((generalLinearTwoAwayFromPIntegralLevel_isCompact ell hell).prod
      (multiplicativeAwayFromPIntegralSubgroup_isCompact
        (ell := ell) (hell := hell)))

/-- The packaged toric target away-from-`p` level is compact open. -/
theorem toricTargetAwayFromPIntegralLevel_isCompactOpen :
    (toricTargetAwayFromPIntegralLevel
      (p := ell) (hp := hell)).IsCompactOpen :=
  ⟨toricTargetAwayFromPIntegralSubgroup_isCompact
      (ell := ell) (hell := hell),
    toricTargetAwayFromPIntegralLevel_isOpen (p := ell) (hp := hell)⟩

end VasiuICM

#print axioms VasiuICM.MultiplicativeAwayFromPCompactness.unitPairPoint_continuous

#print axioms VasiuICM.multiplicativeAwayFromPIntegralSubgroup_isCompact

#print axioms VasiuICM.toricTargetAwayFromPIntegralSubgroup_isCompact

#print axioms VasiuICM.toricTargetAwayFromPIntegralLevel_isCompactOpen
