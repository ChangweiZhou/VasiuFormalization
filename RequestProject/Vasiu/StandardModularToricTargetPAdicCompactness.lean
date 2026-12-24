import RequestProject.Vasiu.StandardModularGL2PAdicCompactness
import RequestProject.Vasiu.StandardModularFixedToricPAdicCompatibility
import RequestProject.Concrete.RepresentedDirectProductTopology

namespace VasiuICM

namespace MultiplicativePAdicCompactness

variable (p : ℕ) [Fact p.Prime]

noncomputable abbrev Group := AffineGroupHopf.multiplicativeGroup ℚ

noncomputable abbrev pointTopology :
    TopologicalSpace ((Group).Points ℚ_[p]) :=
  AffineGroupHopf.Points.evaluationTopology Group ℚ_[p]

def integral (g : Group.Points ℚ_[p]) : Prop :=
  g (LaurentPolynomial.T 1) ∈ rationalPadicIntegralSet p ∧
    g (LaurentPolynomial.T (-1)) ∈ rationalPadicIntegralSet p

theorem integral_one : integral p (1 : Group.Points ℚ_[p]) := by
  constructor
  · rw [AffineGroupHopf.Points.one_apply]
    erw [LaurentPolynomial.counit_T]
    exact GeneralLinearTwoPAdicCompactness.integralSet_one p
  · rw [AffineGroupHopf.Points.one_apply]
    erw [LaurentPolynomial.counit_T]
    exact GeneralLinearTwoPAdicCompactness.integralSet_one p

theorem integral_mul {g h : Group.Points ℚ_[p]}
    (hg : integral p g) (hh : integral p h) : integral p (g * h) := by
  constructor
  · rw [AffineGroupHopf.Points.mul_apply]
    erw [LaurentPolynomial.comul_T]
    exact GeneralLinearTwoPAdicCompactness.integralSet_mul p hg.1 hh.1
  · rw [AffineGroupHopf.Points.mul_apply]
    erw [LaurentPolynomial.comul_T]
    exact GeneralLinearTwoPAdicCompactness.integralSet_mul p hg.2 hh.2

theorem integral_inv {g : Group.Points ℚ_[p]}
    (hg : integral p g) : integral p g⁻¹ := by
  constructor
  · rw [AffineGroupHopf.Points.inv_apply]
    erw [LaurentPolynomial.antipode_T]
    simpa using! hg.2
  · rw [AffineGroupHopf.Points.inv_apply]
    erw [LaurentPolynomial.antipode_T]
    simpa using! hg.1

noncomputable def integralSubgroup : Subgroup (Group.Points ℚ_[p]) where
  carrier := {g | integral p g}
  one_mem' := integral_one p
  mul_mem' := fun hg hh => integral_mul p hg hh
  inv_mem' := fun hg => integral_inv p hg

theorem integralSubgroup_isOpen :
    @IsOpen (Group.Points ℚ_[p]) (pointTopology p)
      (integralSubgroup p : Set (Group.Points ℚ_[p])) := by
  letI : TopologicalSpace (Group.Points ℚ_[p]) := pointTopology p
  change IsOpen
    ({g : Group.Points ℚ_[p] |
        g (LaurentPolynomial.T 1) ∈ rationalPadicIntegralSet p} ∩
      {g : Group.Points ℚ_[p] |
        g (LaurentPolynomial.T (-1)) ∈ rationalPadicIntegralSet p})
  exact IsOpen.inter
    ((rationalPadicIntegralSet_isOpen p).preimage
      (AffineGroupHopf.Points.evaluation_continuous
        Group ℚ_[p] (LaurentPolynomial.T 1)))
    ((rationalPadicIntegralSet_isOpen p).preimage
      (AffineGroupHopf.Points.evaluation_continuous
        Group ℚ_[p] (LaurentPolynomial.T (-1))))

def unitPairSet : Set (ℤ_[p] × ℤ_[p]) :=
  {z | z.1 * z.2 = 1 ∧ z.2 * z.1 = 1}

theorem unitPairSet_isClosed : IsClosed (unitPairSet p) := by
  rw [unitPairSet, Set.setOf_and]
  apply IsClosed.inter
  · exact isClosed_eq (continuous_fst.mul continuous_snd) continuous_const
  · exact isClosed_eq (continuous_snd.mul continuous_fst) continuous_const

noncomputable def UnitPairs := unitPairSet p

noncomputable local instance unitPairsCompactSpace :
    CompactSpace (UnitPairs p) := by
  exact isCompact_iff_compactSpace.mp (unitPairSet_isClosed p).isCompact

noncomputable def unitPairUnit (z : UnitPairs p) : ℚ_[p]ˣ :=
  { val := GeneralLinearTwoPAdicCompactness.integralRingHom p z.1.1
    inv := GeneralLinearTwoPAdicCompactness.integralRingHom p z.1.2
    val_inv := by rw [← map_mul, z.2.1, map_one]
    inv_val := by rw [← map_mul, z.2.2, map_one] }

noncomputable def unitPairAlgHom (z : UnitPairs p) :
    LaurentPolynomial ℚ →ₐ[ℚ] ℚ_[p] where
  toRingHom := LaurentPolynomial.eval₂
    (algebraMap ℚ ℚ_[p]) (unitPairUnit p z)
  commutes' r := LaurentPolynomial.eval₂_C
    (algebraMap ℚ ℚ_[p]) (unitPairUnit p z) r

noncomputable def unitPairPoint (z : UnitPairs p) : Group.Points ℚ_[p] :=
  AffineGroupHopf.Points.ofAlgHom (unitPairAlgHom p z)

theorem unitPairPoint_T (z : UnitPairs p) (n : ℤ) :
    unitPairPoint p z (LaurentPolynomial.T n) =
      ((unitPairUnit p z) ^ n).val := by
  exact LaurentPolynomial.eval₂_T
    (algebraMap ℚ ℚ_[p]) (unitPairUnit p z) n

theorem unitPairFirst_continuous :
    Continuous (fun z : UnitPairs p =>
      GeneralLinearTwoPAdicCompactness.integralRingHom p z.1.1) :=
  continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)

theorem unitPairSecond_continuous :
    Continuous (fun z : UnitPairs p =>
      GeneralLinearTwoPAdicCompactness.integralRingHom p z.1.2) :=
  continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)

theorem unitPair_zpow_continuous (n : ℤ) :
    Continuous (fun z : UnitPairs p => ((unitPairUnit p z) ^ n).val) := by
  cases n with
  | ofNat n =>
      simpa [unitPairUnit] using! (unitPairFirst_continuous p).pow n
  | negSucc n =>
      convert (unitPairSecond_continuous p).pow (n + 1) using 1
      -- Mathlib v4.31: `convert` no longer closes the remaining definitional goal.
      all_goals first
        | with_unfolding_all rfl
        | (funext z; with_unfolding_all rfl)

theorem unitPairPoint_eval_continuous (x : LaurentPolynomial ℚ) :
    Continuous (fun z : UnitPairs p => unitPairPoint p z x) := by
  induction x using LaurentPolynomial.induction_on' with
  | add x y hx hy =>
      convert hx.add hy using 1
      funext z
      exact map_add (AffineGroupHopf.Points.toAlgHom (unitPairPoint p z)) x y
  | C_mul_T n a =>
      have h := (continuous_const : Continuous
        (fun _ : UnitPairs p => algebraMap ℚ ℚ_[p] a)).mul
        (unitPair_zpow_continuous p n)
      convert h using 1
      funext z
      change unitPairAlgHom p z
          (LaurentPolynomial.C a * LaurentPolynomial.T n) = _
      rw [map_mul]
      change
        LaurentPolynomial.eval₂ (algebraMap ℚ ℚ_[p])
            (unitPairUnit p z) (LaurentPolynomial.C a) *
          LaurentPolynomial.eval₂ (algebraMap ℚ ℚ_[p])
            (unitPairUnit p z) (LaurentPolynomial.T n) = _
      rw [LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T]
      rfl

theorem unitPairPoint_continuous :
    @Continuous (UnitPairs p) (Group.Points ℚ_[p])
      _ (pointTopology p) (unitPairPoint p) := by
  rw [continuous_induced_rng]
  exact continuous_pi fun x => unitPairPoint_eval_continuous p x

theorem unitPairPoint_T_one (z : UnitPairs p) :
    unitPairPoint p z (LaurentPolynomial.T 1) =
      GeneralLinearTwoPAdicCompactness.integralRingHom p z.1.1 := by
  simpa [unitPairUnit] using! unitPairPoint_T p z 1

theorem unitPairPoint_T_neg_one (z : UnitPairs p) :
    unitPairPoint p z (LaurentPolynomial.T (-1)) =
      GeneralLinearTwoPAdicCompactness.integralRingHom p z.1.2 := by
  simpa [unitPairUnit] using! unitPairPoint_T p z (-1)

theorem unitPairPoint_mem (z : UnitPairs p) :
    integral p (unitPairPoint p z) := by
  constructor
  · rw [unitPairPoint_T_one]
    exact (GeneralLinearTwoPAdicCompactness.mem_integralSet_iff_range p _).mpr ⟨z.1.1, rfl⟩
  · rw [unitPairPoint_T_neg_one]
    exact (GeneralLinearTwoPAdicCompactness.mem_integralSet_iff_range p _).mpr ⟨z.1.2, rfl⟩

theorem unitPairPoint_surjective
    (g : Group.Points ℚ_[p]) (hg : integral p g) :
    ∃ z : UnitPairs p, unitPairPoint p z = g := by
  obtain ⟨a, ha⟩ := (GeneralLinearTwoPAdicCompactness.mem_integralSet_iff_range p _).mp hg.1
  obtain ⟨b, hb⟩ := (GeneralLinearTwoPAdicCompactness.mem_integralSet_iff_range p _).mp hg.2
  change GeneralLinearTwoPAdicCompactness.integralRingHom p a =
    g (LaurentPolynomial.T 1) at ha
  change GeneralLinearTwoPAdicCompactness.integralRingHom p b =
    g (LaurentPolynomial.T (-1)) at hb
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
    apply GeneralLinearTwoPAdicCompactness.integralRingHom_injective p
    calc
      GeneralLinearTwoPAdicCompactness.integralRingHom p (a * b) =
          GeneralLinearTwoPAdicCompactness.integralRingHom p a *
            GeneralLinearTwoPAdicCompactness.integralRingHom p b := map_mul _ _ _
      _ = g (LaurentPolynomial.T 1) * g (LaurentPolynomial.T (-1)) := by
        rw [ha, hb]
      _ = 1 := hginv
      _ = GeneralLinearTwoPAdicCompactness.integralRingHom p 1 := (map_one _).symm
  have hba : b * a = 1 := by simpa [mul_comm] using! hab
  let z : UnitPairs p := ⟨(a, b), hab, hba⟩
  refine ⟨z, ?_⟩
  apply AffineGroupHopf.Points.ext
  intro x
  induction x using LaurentPolynomial.induction_on' with
  | add x y hx hy =>
      calc
        unitPairPoint p z (x + y) =
            unitPairPoint p z x + unitPairPoint p z y :=
          map_add (AffineGroupHopf.Points.toAlgHom (unitPairPoint p z)) x y
        _ = g x + g y := by rw [hx, hy]
        _ = g (x + y) :=
          (map_add (AffineGroupHopf.Points.toAlgHom g) x y).symm
  | C_mul_T n c =>
      have hC : unitPairPoint p z (LaurentPolynomial.C c) =
          g (LaurentPolynomial.C c) := by
        rw [LaurentPolynomial.C_eq_algebraMap]
        exact ((AffineGroupHopf.Points.toAlgHom
          (unitPairPoint p z)).commutes c).trans
          ((AffineGroupHopf.Points.toAlgHom g).commutes c).symm
      have hT : unitPairPoint p z (LaurentPolynomial.T n) =
          g (LaurentPolynomial.T n) := by
        cases n with
        | ofNat n =>
            have hpow : LaurentPolynomial.T (Int.ofNat n) =
                (LaurentPolynomial.T 1 : LaurentPolynomial ℚ) ^ n := by
              rw [LaurentPolynomial.T_pow]
              congr
              simp
            calc
              unitPairPoint p z (LaurentPolynomial.T (Int.ofNat n)) =
                  unitPairPoint p z (LaurentPolynomial.T 1 ^ n) :=
                congrArg (unitPairPoint p z) hpow
              _ = unitPairPoint p z (LaurentPolynomial.T 1) ^ n :=
                map_pow (AffineGroupHopf.Points.toAlgHom
                  (unitPairPoint p z)) _ n
              _ = g (LaurentPolynomial.T 1) ^ n := by
                rw [unitPairPoint_T_one, ha]
              _ = g (LaurentPolynomial.T 1 ^ n) :=
                (map_pow (AffineGroupHopf.Points.toAlgHom g) _ n).symm
              _ = g (LaurentPolynomial.T (Int.ofNat n)) := congrArg g hpow.symm
        | negSucc n =>
            have hpow : LaurentPolynomial.T (Int.negSucc n) =
                (LaurentPolynomial.T (-1) : LaurentPolynomial ℚ) ^ (n + 1) := by
              rw [LaurentPolynomial.T_pow]
              congr
              simp
            calc
              unitPairPoint p z (LaurentPolynomial.T (Int.negSucc n)) =
                  unitPairPoint p z (LaurentPolynomial.T (-1) ^ (n + 1)) :=
                congrArg (unitPairPoint p z) hpow
              _ = unitPairPoint p z (LaurentPolynomial.T (-1)) ^ (n + 1) :=
                map_pow (AffineGroupHopf.Points.toAlgHom
                  (unitPairPoint p z)) _ (n + 1)
              _ = g (LaurentPolynomial.T (-1)) ^ (n + 1) := by
                rw [unitPairPoint_T_neg_one, hb]
              _ = g (LaurentPolynomial.T (-1) ^ (n + 1)) :=
                (map_pow (AffineGroupHopf.Points.toAlgHom g) _ (n + 1)).symm
              _ = g (LaurentPolynomial.T (Int.negSucc n)) := congrArg g hpow.symm
      calc
        unitPairPoint p z (LaurentPolynomial.C c * LaurentPolynomial.T n) =
            unitPairPoint p z (LaurentPolynomial.C c) *
              unitPairPoint p z (LaurentPolynomial.T n) :=
          map_mul (AffineGroupHopf.Points.toAlgHom (unitPairPoint p z)) _ _
        _ = g (LaurentPolynomial.C c) * g (LaurentPolynomial.T n) := by
          rw [hC, hT]
        _ = g (LaurentPolynomial.C c * LaurentPolynomial.T n) :=
          (map_mul (AffineGroupHopf.Points.toAlgHom g) _ _).symm

theorem unitPairPoint_range :
    Set.range (unitPairPoint p) =
      (integralSubgroup p : Set (Group.Points ℚ_[p])) := by
  ext g
  constructor
  · rintro ⟨z, rfl⟩
    exact unitPairPoint_mem p z
  · intro hg
    exact unitPairPoint_surjective p g hg

theorem integralSubgroup_isCompact :
    @IsCompact (Group.Points ℚ_[p]) (pointTopology p)
      (integralSubgroup p : Set (Group.Points ℚ_[p])) := by
  letI : TopologicalSpace (Group.Points ℚ_[p]) := pointTopology p
  rw [← unitPairPoint_range]
  simpa only [Set.image_univ] using!
    (isCompact_univ.image (unitPairPoint_continuous p))

theorem integralSubgroup_isCompactOpen :
    @IsCompact (Group.Points ℚ_[p]) (pointTopology p)
        (integralSubgroup p : Set (Group.Points ℚ_[p])) ∧
      @IsOpen (Group.Points ℚ_[p]) (pointTopology p)
        (integralSubgroup p : Set (Group.Points ℚ_[p])) :=
  ⟨integralSubgroup_isCompact p, integralSubgroup_isOpen p⟩

end MultiplicativePAdicCompactness

namespace ToricTargetPAdicCompactness

variable (p : ℕ) [Fact p.Prime]

noncomputable local instance intLocalizedAtPadicIntAlgebra :
    Algebra (IntLocalizedAt p (Fact.out)) ℤ_[p] :=
  RingHom.toAlgebra (intLocalizedAtToPadicInt p)

noncomputable local instance intLocalizedAtPadicAlgebra :
    Algebra (IntLocalizedAt p (Fact.out)) ℚ_[p] :=
  RingHom.toAlgebra (intLocalizedAtToPadic p)

local instance intLocalizedAtPadicIntPadicTower :
    IsScalarTower (IntLocalizedAt p (Fact.out)) ℤ_[p] ℚ_[p] :=
  IsScalarTower.of_algebraMap_eq'
    (padicInt_inclusion_comp_intLocalizedAtToPadicInt p).symm

local instance intLocalizedAtRatPadicTower :
    IsScalarTower (IntLocalizedAt p (Fact.out)) ℚ ℚ_[p] :=
  IsScalarTower.of_algebraMap_eq' rfl


theorem multiplicativePadicIntegralPointsMap_T
    (x : (FixedStandardIntegralModelAtP.multiplicative p (Fact.out)).model.Points ℤ_[p])
    (n : ℤ) :
    (FixedStandardIntegralModelAtP.multiplicative p (Fact.out)).padicIntegralPointsMap p x
        (LaurentPolynomial.T n) =
      algebraMap ℤ_[p] ℚ_[p]
        (x (LaurentPolynomial.T n)) := by
  change
    ((AffineGroupHopf.pointsBaseChangeEquiv
        (FixedStandardIntegralModelAtP.multiplicative p (Fact.out)).model ℚ ℚ_[p]).symm
      (AffineGroupHopf.Points.mapAlg
        (FixedStandardIntegralModelAtP.multiplicative p (Fact.out)).model
        (IsScalarTower.toAlgHom
          (IntLocalizedAt p (Fact.out)) ℤ_[p] ℚ_[p]) x))
      ((FixedStandardIntegralModelAtP.multiplicative p (Fact.out)).genericFibreComparison
        (LaurentPolynomial.T n)) = _
  change
    ((AffineGroupHopf.pointsBaseChangeEquiv
        (FixedStandardIntegralModelAtP.multiplicative p (Fact.out)).model ℚ ℚ_[p]).symm
      (AffineGroupHopf.Points.mapAlg
        (FixedStandardIntegralModelAtP.multiplicative p (Fact.out)).model
        (IsScalarTower.toAlgHom
          (IntLocalizedAt p (Fact.out)) ℤ_[p] ℚ_[p]) x))
      ((multiplicativeGroupBaseChangeEquiv
        (IntLocalizedAt p (Fact.out)) ℚ).symm
          (LaurentPolynomial.T n)) = _
  have hT :
      (multiplicativeGroupBaseChangeEquiv
        (IntLocalizedAt p (Fact.out)) ℚ).symm
          (LaurentPolynomial.T n) =
        (1 : ℚ) ⊗ₜ[IntLocalizedAt p (Fact.out)]
          (LaurentPolynomial.T n :
            LaurentPolynomial (IntLocalizedAt p (Fact.out))) := by
    apply (multiplicativeGroupBaseChangeEquiv
      (IntLocalizedAt p (Fact.out)) ℚ).injective
    change
      (multiplicativeGroupBaseChangeEquiv
          (IntLocalizedAt p (Fact.out)) ℚ)
        ((multiplicativeGroupBaseChangeEquiv
          (IntLocalizedAt p (Fact.out)) ℚ).symm
            (LaurentPolynomial.T n)) =
      (multiplicativeGroupBaseChangeEquiv
          (IntLocalizedAt p (Fact.out)) ℚ)
        ((1 : ℚ) ⊗ₜ[IntLocalizedAt p (Fact.out)]
          (LaurentPolynomial.T n :
            LaurentPolynomial (IntLocalizedAt p (Fact.out))))
    rw [BialgEquiv.apply_symm_apply]
    exact (laurentBaseChangeBialgEquiv_one_tmul_T
      (IntLocalizedAt p (Fact.out)) ℚ n).symm
  rw [hT, AffineGroupHopf.pointsBaseChangeEquiv_symm_apply]
  rw [AffineGroupHopf.Points.mapAlg_apply, map_one, one_mul]
  rfl

theorem multiplicativePadicIntegralPointsMap_mem
    (x : (FixedStandardIntegralModelAtP.multiplicative p (Fact.out)).model.Points ℤ_[p]) :
    (FixedStandardIntegralModelAtP.multiplicative p (Fact.out)).padicIntegralPointsMap p x ∈
      MultiplicativePAdicCompactness.integralSubgroup p := by
  constructor
  · rw [multiplicativePadicIntegralPointsMap_T]
    exact (GeneralLinearTwoPAdicCompactness.mem_integralSet_iff_range p _).mpr
      ⟨x (LaurentPolynomial.T 1), rfl⟩
  · rw [multiplicativePadicIntegralPointsMap_T]
    exact (GeneralLinearTwoPAdicCompactness.mem_integralSet_iff_range p _).mpr
      ⟨x (LaurentPolynomial.T (-1)), rfl⟩

noncomputable def sourceUnitPairUnit
    (z : MultiplicativePAdicCompactness.UnitPairs p) : ℤ_[p]ˣ :=
  { val := z.1.1
    inv := z.1.2
    val_inv := z.2.1
    inv_val := z.2.2 }

noncomputable def sourceUnitPairAlgHom
    (z : MultiplicativePAdicCompactness.UnitPairs p) :
    LaurentPolynomial (IntLocalizedAt p (Fact.out)) →ₐ[
      IntLocalizedAt p (Fact.out)] ℤ_[p] where
  toRingHom := LaurentPolynomial.eval₂
    (algebraMap (IntLocalizedAt p (Fact.out)) ℤ_[p])
    (sourceUnitPairUnit p z)
  commutes' r := LaurentPolynomial.eval₂_C
    (algebraMap (IntLocalizedAt p (Fact.out)) ℤ_[p])
    (sourceUnitPairUnit p z) r

noncomputable def sourceUnitPairPoint
    (z : MultiplicativePAdicCompactness.UnitPairs p) :
    (FixedStandardIntegralModelAtP.multiplicative p (Fact.out)).model.Points ℤ_[p] :=
  AffineGroupHopf.Points.ofAlgHom (sourceUnitPairAlgHom p z)

theorem sourceUnitPairPoint_maps
    (z : MultiplicativePAdicCompactness.UnitPairs p) :
    (FixedStandardIntegralModelAtP.multiplicative p (Fact.out)).padicIntegralPointsMap p
        (sourceUnitPairPoint p z) =
      MultiplicativePAdicCompactness.unitPairPoint p z := by
  apply AffineGroupHopf.Points.ext
  intro x
  induction x using LaurentPolynomial.induction_on' with
  | add x y hx hy =>
      calc
        (FixedStandardIntegralModelAtP.multiplicative p (Fact.out)).padicIntegralPointsMap p
            (sourceUnitPairPoint p z) (x + y) =
          (FixedStandardIntegralModelAtP.multiplicative p (Fact.out)).padicIntegralPointsMap p
              (sourceUnitPairPoint p z) x +
            (FixedStandardIntegralModelAtP.multiplicative p (Fact.out)).padicIntegralPointsMap p
              (sourceUnitPairPoint p z) y :=
            map_add (AffineGroupHopf.Points.toAlgHom _) x y
        _ = MultiplicativePAdicCompactness.unitPairPoint p z x +
            MultiplicativePAdicCompactness.unitPairPoint p z y := by rw [hx, hy]
        _ = MultiplicativePAdicCompactness.unitPairPoint p z (x + y) :=
          (map_add (AffineGroupHopf.Points.toAlgHom
            (MultiplicativePAdicCompactness.unitPairPoint p z)) x y).symm
  | C_mul_T n c =>
      have hC :
          (FixedStandardIntegralModelAtP.multiplicative p (Fact.out)).padicIntegralPointsMap p
              (sourceUnitPairPoint p z) (LaurentPolynomial.C c) =
            MultiplicativePAdicCompactness.unitPairPoint p z (LaurentPolynomial.C c) := by
        rw [LaurentPolynomial.C_eq_algebraMap]
        exact ((AffineGroupHopf.Points.toAlgHom
          ((FixedStandardIntegralModelAtP.multiplicative p (Fact.out)).padicIntegralPointsMap p
            (sourceUnitPairPoint p z))).commutes c).trans
          ((AffineGroupHopf.Points.toAlgHom
            (MultiplicativePAdicCompactness.unitPairPoint p z)).commutes c).symm
      have hT :
          (FixedStandardIntegralModelAtP.multiplicative p (Fact.out)).padicIntegralPointsMap p
              (sourceUnitPairPoint p z) (LaurentPolynomial.T n) =
            MultiplicativePAdicCompactness.unitPairPoint p z (LaurentPolynomial.T n) := by
        rw [multiplicativePadicIntegralPointsMap_T,
          MultiplicativePAdicCompactness.unitPairPoint_T]
        change
          algebraMap ℤ_[p] ℚ_[p]
              (sourceUnitPairAlgHom p z (LaurentPolynomial.T n)) =
            ((MultiplicativePAdicCompactness.unitPairUnit p z) ^ n).val
        change
          algebraMap ℤ_[p] ℚ_[p]
              (LaurentPolynomial.eval₂
                (algebraMap (IntLocalizedAt p (Fact.out)) ℤ_[p])
                (sourceUnitPairUnit p z) (LaurentPolynomial.T n)) = _
        rw [LaurentPolynomial.eval₂_T]
        change
          GeneralLinearTwoPAdicCompactness.integralRingHom p
              (((sourceUnitPairUnit p z) ^ n).val) =
            ((MultiplicativePAdicCompactness.unitPairUnit p z) ^ n).val
        let F := Units.map (GeneralLinearTwoPAdicCompactness.integralRingHom p).toMonoidHom
        have hunit : F (sourceUnitPairUnit p z) =
            MultiplicativePAdicCompactness.unitPairUnit p z := by
          apply Units.ext
          rfl
        calc
          GeneralLinearTwoPAdicCompactness.integralRingHom p
                (((sourceUnitPairUnit p z) ^ n).val) =
              (F ((sourceUnitPairUnit p z) ^ n)).val := by
            exact (Units.coe_map
              (GeneralLinearTwoPAdicCompactness.integralRingHom p).toMonoidHom _).symm
          _ = ((F (sourceUnitPairUnit p z)) ^ n).val := by
            exact congrArg Units.val
              (map_zpow F (sourceUnitPairUnit p z) n)
          _ = ((MultiplicativePAdicCompactness.unitPairUnit p z) ^ n).val := by rw [hunit]
      calc
        (FixedStandardIntegralModelAtP.multiplicative p (Fact.out)).padicIntegralPointsMap p
            (sourceUnitPairPoint p z)
              (LaurentPolynomial.C c * LaurentPolynomial.T n) =
          (FixedStandardIntegralModelAtP.multiplicative p (Fact.out)).padicIntegralPointsMap p
                (sourceUnitPairPoint p z) (LaurentPolynomial.C c) *
            (FixedStandardIntegralModelAtP.multiplicative p (Fact.out)).padicIntegralPointsMap p
            (sourceUnitPairPoint p z) (LaurentPolynomial.T n) :=
          map_mul (AffineGroupHopf.Points.toAlgHom
            ((FixedStandardIntegralModelAtP.multiplicative p (Fact.out)).padicIntegralPointsMap p
              (sourceUnitPairPoint p z))) _ _
        _ = MultiplicativePAdicCompactness.unitPairPoint p z (LaurentPolynomial.C c) *
            MultiplicativePAdicCompactness.unitPairPoint p z (LaurentPolynomial.T n) := by
          rw [hC, hT]
        _ = MultiplicativePAdicCompactness.unitPairPoint p z
              (LaurentPolynomial.C c * LaurentPolynomial.T n) :=
          (map_mul (AffineGroupHopf.Points.toAlgHom
            (MultiplicativePAdicCompactness.unitPairPoint p z)) _ _).symm

theorem multiplicativeIntegralSubgroup_mem_padicLevel
    (g : MultiplicativePAdicCompactness.Group.Points ℚ_[p])
    (hg : g ∈ MultiplicativePAdicCompactness.integralSubgroup p) :
    g ∈ (fixedMultiplicativePAdicLevel p (Fact.out)).subgroup := by
  obtain ⟨z, hz⟩ := MultiplicativePAdicCompactness.unitPairPoint_surjective p g hg
  refine ⟨sourceUnitPairPoint p z, ?_⟩
  rw [sourceUnitPairPoint_maps, hz]

theorem multiplicativePAdicLevel_subgroup_eq :
    (fixedMultiplicativePAdicLevel p (Fact.out)).subgroup =
      MultiplicativePAdicCompactness.integralSubgroup p := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    exact multiplicativePadicIntegralPointsMap_mem p x
  · exact multiplicativeIntegralSubgroup_mem_padicLevel p g

noncomputable abbrev pointTopology :
    TopologicalSpace (ModularCurveToricTarget.group.Points ℚ_[p]) :=
  AffineGroupHopf.Points.evaluationTopology
    ModularCurveToricTarget.group ℚ_[p]

noncomputable def integralSubgroup :
    Subgroup (ModularCurveToricTarget.group.Points ℚ_[p]) :=
  Subgroup.comap
      (AffineGroupHopf.Hom.pointsMap (A := ℚ_[p])
        ModularCurveToricTarget.toCover)
      (GeneralLinearTwoPAdicCompactness.integralLevel p) ⊓
    Subgroup.comap
      (AffineGroupHopf.Hom.pointsMap (A := ℚ_[p])
        ModularCurveToricTarget.toTorus)
      (MultiplicativePAdicCompactness.integralSubgroup p)

noncomputable def level :
    PAdicLevel p (Fact.out) ModularCurveToricTarget.group :=
  ⟨integralSubgroup p⟩

theorem integralSubgroup_isCompact :
    @IsCompact (ModularCurveToricTarget.group.Points ℚ_[p])
      (pointTopology p)
      (integralSubgroup p :
        Set (ModularCurveToricTarget.group.Points ℚ_[p])) := by
  letI : TopologicalSpace
      (ModularCurveToricTarget.group.Points ℚ_[p]) := pointTopology p
  letI : TopologicalSpace
      (ModularCurveShimura.rationalGroup.Points ℚ_[p]) :=
    GeneralLinearTwoPAdicCompactness.pointTopology p
  letI : TopologicalSpace
      (MultiplicativePAdicCompactness.Group.Points ℚ_[p]) := MultiplicativePAdicCompactness.pointTopology p
  let e : ModularCurveToricTarget.group.Points ℚ_[p] ≃ₜ
      ModularCurveShimura.rationalGroup.Points ℚ_[p] ×
        MultiplicativePAdicCompactness.Group.Points ℚ_[p] :=
    AffineGroupHopf.pointsDirectProductHomeomorph_evaluationTopology
      (G := ModularCurveShimura.rationalGroup)
      (H := MultiplicativePAdicCompactness.Group)
      (A := ℚ_[p])
  have hset :
      (integralSubgroup p :
          Set (ModularCurveToricTarget.group.Points ℚ_[p])) =
        e ⁻¹' ((GeneralLinearTwoPAdicCompactness.integralLevel p :
            Set (ModularCurveShimura.rationalGroup.Points ℚ_[p])) ×ˢ
          (MultiplicativePAdicCompactness.integralSubgroup p :
            Set (MultiplicativePAdicCompactness.Group.Points ℚ_[p]))) := by
    ext g
    change
      (AffineGroupHopf.Hom.pointsMap (A := ℚ_[p])
            ModularCurveToricTarget.toCover g ∈
          GeneralLinearTwoPAdicCompactness.integralLevel p ∧
        AffineGroupHopf.Hom.pointsMap (A := ℚ_[p])
            ModularCurveToricTarget.toTorus g ∈
          MultiplicativePAdicCompactness.integralSubgroup p) ↔
      ((e g).1 ∈ GeneralLinearTwoPAdicCompactness.integralLevel p ∧
        (e g).2 ∈ MultiplicativePAdicCompactness.integralSubgroup p)
    rfl
  rw [hset]
  exact e.isCompact_preimage.mpr
    ((GeneralLinearTwoPAdicCompactness.integralLevel_isCompact p).prod
      (MultiplicativePAdicCompactness.integralSubgroup_isCompact p))

theorem integralSubgroup_isOpen :
    @IsOpen (ModularCurveToricTarget.group.Points ℚ_[p])
      (pointTopology p)
      (integralSubgroup p :
        Set (ModularCurveToricTarget.group.Points ℚ_[p])) := by
  letI : TopologicalSpace
      (ModularCurveToricTarget.group.Points ℚ_[p]) := pointTopology p
  letI : TopologicalSpace
      (ModularCurveShimura.rationalGroup.Points ℚ_[p]) :=
    GeneralLinearTwoPAdicCompactness.pointTopology p
  letI : TopologicalSpace
      (MultiplicativePAdicCompactness.Group.Points ℚ_[p]) := MultiplicativePAdicCompactness.pointTopology p
  change IsOpen
    ((AffineGroupHopf.Hom.pointsMap (A := ℚ_[p])
        ModularCurveToricTarget.toCover) ⁻¹'
        (GeneralLinearTwoPAdicCompactness.integralLevel p :
          Set (ModularCurveShimura.rationalGroup.Points ℚ_[p])) ∩
      (AffineGroupHopf.Hom.pointsMap (A := ℚ_[p])
        ModularCurveToricTarget.toTorus) ⁻¹'
        (MultiplicativePAdicCompactness.integralSubgroup p :
          Set (MultiplicativePAdicCompactness.Group.Points ℚ_[p])))
  exact IsOpen.inter
    ((GeneralLinearTwoPAdicCompactness.integralLevel_isOpen p).preimage
      (AffineGroupHopf.Hom.pointsMap_continuous_evaluationTopology
        ModularCurveToricTarget.toCover))
    ((MultiplicativePAdicCompactness.integralSubgroup_isOpen p).preimage
      (AffineGroupHopf.Hom.pointsMap_continuous_evaluationTopology
        ModularCurveToricTarget.toTorus))

theorem level_isCompactOpen : (level p).IsCompactOpen :=
  ⟨integralSubgroup_isCompact p, integralSubgroup_isOpen p⟩

theorem targetPadicIntegralPointsMap_mem
    (x : (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
      p (Fact.out)).model.Points ℤ_[p]) :
    (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
        p (Fact.out)).padicIntegralPointsMap p x ∈
      integralSubgroup p := by
  change
    AffineGroupHopf.Hom.pointsMap (A := ℚ_[p])
          ModularCurveToricTarget.toCover
          ((FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
            p (Fact.out)).padicIntegralPointsMap p x) ∈
        GeneralLinearTwoPAdicCompactness.integralLevel p ∧
      AffineGroupHopf.Hom.pointsMap (A := ℚ_[p])
          ModularCurveToricTarget.toTorus
          ((FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
            p (Fact.out)).padicIntegralPointsMap p x) ∈
        MultiplicativePAdicCompactness.integralSubgroup p
  constructor
  · have hnat := FixedStandardIntegralModelAtP.padicIntegralPointsMap_naturality p
      (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
        p (Fact.out))
      (FixedStandardIntegralModelAtP.generalLinearTwo p (Fact.out))
      (fixedTargetIntegralToCover p (Fact.out))
      ModularCurveToricTarget.toCover
      (fixedTargetIntegralToCover_genericFibre p (Fact.out)) x
    have hmem :
        (FixedStandardIntegralModelAtP.generalLinearTwo p (Fact.out)).padicIntegralPointsMap
            p (AffineGroupHopf.Hom.pointsMap (A := ℤ_[p])
              (fixedTargetIntegralToCover p (Fact.out)) x) ∈
          GeneralLinearTwoPAdicCompactness.integralLevel p := by
      rw [← GeneralLinearTwoPAdicCompactness.fixedCoverPAdicLevel_subgroup_eq_integralLevel]
      exact ⟨AffineGroupHopf.Hom.pointsMap (A := ℤ_[p])
        (fixedTargetIntegralToCover p (Fact.out)) x, rfl⟩
    exact hnat ▸ hmem
  · have hnat := FixedStandardIntegralModelAtP.padicIntegralPointsMap_naturality p
      (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
        p (Fact.out))
      (FixedStandardIntegralModelAtP.multiplicative p (Fact.out))
      (fixedTargetIntegralToTorus p (Fact.out))
      ModularCurveToricTarget.toTorus
      (fixedTargetIntegralToTorus_genericFibre p (Fact.out)) x
    have hmem :
        (FixedStandardIntegralModelAtP.multiplicative p (Fact.out)).padicIntegralPointsMap p
            (AffineGroupHopf.Hom.pointsMap (A := ℤ_[p])
              (fixedTargetIntegralToTorus p (Fact.out)) x) ∈
          MultiplicativePAdicCompactness.integralSubgroup p := by
      rw [← multiplicativePAdicLevel_subgroup_eq]
      exact ⟨AffineGroupHopf.Hom.pointsMap (A := ℤ_[p])
        (fixedTargetIntegralToTorus p (Fact.out)) x, rfl⟩
    exact hnat ▸ hmem

theorem targetIntegralSubgroup_mem_padicLevel
    (g : ModularCurveToricTarget.group.Points ℚ_[p])
    (hg : g ∈ integralSubgroup p) :
    g ∈ (fixedTargetPAdicLevel p (Fact.out)).subgroup := by
  let eQ : ModularCurveToricTarget.group.Points ℚ_[p] ≃*
      ModularCurveShimura.rationalGroup.Points ℚ_[p] ×
        MultiplicativePAdicCompactness.Group.Points ℚ_[p] :=
    AffineGroupHopf.pointsDirectProductEquiv
  change (eQ g).1 ∈ GeneralLinearTwoPAdicCompactness.integralLevel p ∧
    (eQ g).2 ∈ MultiplicativePAdicCompactness.integralSubgroup p at hg
  have hcover : (eQ g).1 ∈
      (fixedCoverPAdicLevel p (Fact.out)).subgroup := by
    rw [GeneralLinearTwoPAdicCompactness.fixedCoverPAdicLevel_subgroup_eq_integralLevel]
    exact hg.1
  obtain ⟨xCover, hxCover⟩ := hcover
  have htorus : (eQ g).2 ∈ (fixedMultiplicativePAdicLevel p (Fact.out)).subgroup := by
    rw [multiplicativePAdicLevel_subgroup_eq]
    exact hg.2
  obtain ⟨xTorus, hxTorus⟩ := htorus
  let eZ :
      (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
          p (Fact.out)).model.Points ℤ_[p] ≃*
        (FixedStandardIntegralModelAtP.generalLinearTwo
            p (Fact.out)).model.Points ℤ_[p] ×
          (FixedStandardIntegralModelAtP.multiplicative p (Fact.out)).model.Points ℤ_[p] :=
    AffineGroupHopf.pointsDirectProductEquiv
  let x :
      (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
        p (Fact.out)).model.Points ℤ_[p] :=
    eZ.symm (xCover, xTorus)
  refine ⟨x, ?_⟩
  apply eQ.injective
  apply Prod.ext
  · change
      AffineGroupHopf.Hom.pointsMap (A := ℚ_[p])
          ModularCurveToricTarget.toCover
          ((FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
            p (Fact.out)).padicIntegralPointsMap p x) =
        (eQ g).1
    have hnat := FixedStandardIntegralModelAtP.padicIntegralPointsMap_naturality p
      (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
        p (Fact.out))
      (FixedStandardIntegralModelAtP.generalLinearTwo p (Fact.out))
      (fixedTargetIntegralToCover p (Fact.out))
      ModularCurveToricTarget.toCover
      (fixedTargetIntegralToCover_genericFibre p (Fact.out)) x
    have hxproj :
        AffineGroupHopf.Hom.pointsMap (A := ℤ_[p])
            (fixedTargetIntegralToCover p (Fact.out)) x = xCover := by
      change (eZ x).1 = xCover
      simpa [x] using! congrArg Prod.fst
        (eZ.apply_symm_apply (xCover, xTorus))
    calc
      AffineGroupHopf.Hom.pointsMap (A := ℚ_[p])
          ModularCurveToricTarget.toCover
          ((FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
            p (Fact.out)).padicIntegralPointsMap p x) =
        (FixedStandardIntegralModelAtP.generalLinearTwo p (Fact.out)).padicIntegralPointsMap
          p (AffineGroupHopf.Hom.pointsMap (A := ℤ_[p])
            (fixedTargetIntegralToCover p (Fact.out)) x) := hnat.symm
      _ = (eQ g).1 := by rw [hxproj, hxCover]
  · change
      AffineGroupHopf.Hom.pointsMap (A := ℚ_[p])
          ModularCurveToricTarget.toTorus
          ((FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
            p (Fact.out)).padicIntegralPointsMap p x) =
        (eQ g).2
    have hnat := FixedStandardIntegralModelAtP.padicIntegralPointsMap_naturality p
      (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
        p (Fact.out))
      (FixedStandardIntegralModelAtP.multiplicative p (Fact.out))
      (fixedTargetIntegralToTorus p (Fact.out))
      ModularCurveToricTarget.toTorus
      (fixedTargetIntegralToTorus_genericFibre p (Fact.out)) x
    have hxproj :
        AffineGroupHopf.Hom.pointsMap (A := ℤ_[p])
            (fixedTargetIntegralToTorus p (Fact.out)) x = xTorus := by
      change (eZ x).2 = xTorus
      simpa [x] using! congrArg Prod.snd
        (eZ.apply_symm_apply (xCover, xTorus))
    calc
      AffineGroupHopf.Hom.pointsMap (A := ℚ_[p])
          ModularCurveToricTarget.toTorus
          ((FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
            p (Fact.out)).padicIntegralPointsMap p x) =
        (FixedStandardIntegralModelAtP.multiplicative p (Fact.out)).padicIntegralPointsMap p
          (AffineGroupHopf.Hom.pointsMap (A := ℤ_[p])
            (fixedTargetIntegralToTorus p (Fact.out)) x) := hnat.symm
      _ = (eQ g).2 := by rw [hxproj, hxTorus]

theorem fixedTargetPAdicLevel_subgroup_eq :
    (fixedTargetPAdicLevel p (Fact.out)).subgroup = integralSubgroup p := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    exact targetPadicIntegralPointsMap_mem p x
  · exact targetIntegralSubgroup_mem_padicLevel p g

theorem fixedTargetPAdicLevel_isCompactOpen :
    (fixedTargetPAdicLevel p (Fact.out)).IsCompactOpen := by
  constructor
  · rw [fixedTargetPAdicLevel_subgroup_eq]
    exact integralSubgroup_isCompact p
  · rw [fixedTargetPAdicLevel_subgroup_eq]
    exact integralSubgroup_isOpen p

end ToricTargetPAdicCompactness

/-- The canonical `(GL₂ × G_m)(ℤ_p)` target level is compact open. -/
theorem fixedTargetPAdicLevel_isCompactOpen
    (p : ℕ) (hp : p.Prime) :
    (fixedTargetPAdicLevel p hp).IsCompactOpen := by
  letI : Fact p.Prime := ⟨hp⟩
  exact ToricTargetPAdicCompactness.fixedTargetPAdicLevel_isCompactOpen p

end VasiuICM
