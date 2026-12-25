import RequestProject.Vasiu.PeriodStageHolomorphic

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

/-!
# The values of the stage coordinates at a period point, explicitly

At the period point `(J, k)` the six generating coordinates of the stage (the level-three
parameters `b`, `c` and the two affine coordinates of each level-`N` marked point) take the
explicit values `nX`, `nY` of `PeriodStageHolomorphic`, evaluated at the period of `J`, with
real arguments the entries of the residues of `k` divided by the level.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularEllipticLattice StandardModularPeriodWeierstrass
open StandardModularHodgePeriod WeierstrassCurve GeneralLinearTwoAwayFromPCompactness
open WeierstrassCubic OriginalMarkedFamily

/-- The real division coordinates attached to a residue matrix and a column. -/
def residueCoord {N : ℕ} (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) (i j : Fin 2) : ℝ :=
  ((((C i j).val : ℕ) : ℤ) : ℝ) / N

theorem stageValue_explicit (p : ℕ) (hp : p.Prime) (h3p : Nat.Coprime 3 p)
    (i : AwayRationalDrinfeldIndex p) (J : HodgeDomain)
    (k : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp)) :
    let g := awayIntegralMatrixResidue p hp 3 (by decide) h3p k
    let C := awayIntegralMatrixResidue p hp i.val (by have := i.two_le; omega) i.coprime k
    let phi := residualPeriodClassifyingMap J g
    let α₀ := residueCoord g 0 0
    let β₀ := residueCoord g 1 0
    let α₁ := residueCoord g 0 1
    let β₁ := residueCoord g 1 1
    ny0 α₀ β₀ (period J) ≠ 0 ∧ nden α₀ β₀ α₁ β₁ (period J) ≠ 0 ∧
    phi StandardModularFineLevelThreeScheme.c = nX α₀ β₀ α₁ β₁ α₁ β₁ (period J) ∧
    phi (StandardModularFineLevelThreeScheme.b + StandardModularFineLevelThreeScheme.c) =
      nY α₀ β₀ α₁ β₁ α₁ β₁ (period J) ∧
    (∀ a : StandardModularFineLevelThreeScheme.CoordinateRing,
      stageValue p hp h3p i J k (algebraMap (StandardModularIntegralLevelThree.CoordinateRing ℚ) _ a) = phi a) ∧
    stageValue p hp h3p i J k ((awayIndependentRationalStage p i).firstAffine (affineX _)) =
      nX α₀ β₀ α₁ β₁ (residueCoord C 0 0) (residueCoord C 1 0) (period J) ∧
    stageValue p hp h3p i J k ((awayIndependentRationalStage p i).firstAffine (affineY _)) =
      nY α₀ β₀ α₁ β₁ (residueCoord C 0 0) (residueCoord C 1 0) (period J) ∧
    stageValue p hp h3p i J k ((awayIndependentRationalStage p i).secondAffine (affineX _)) =
      nX α₀ β₀ α₁ β₁ (residueCoord C 0 1) (residueCoord C 1 1) (period J) ∧
    stageValue p hp h3p i J k ((awayIndependentRationalStage p i).secondAffine (affineY _)) =
      nY α₀ β₀ α₁ β₁ (residueCoord C 0 1) (residueCoord C 1 1) (period J) := by
  intro g C phi α₀ β₀ α₁ β₁
  obtain ⟨V, x0, y0, x1, y1, hP, hQ, hp0, hq0, hV, h0x, h0y, h1x, h1y, hbase, hfirst, hsecond⟩ :=
    stageValue_coordinates p hp h3p i J k
  have e0 : awayPeriodLevelPoint p hp J 3 (by decide) h3p k (1,0) =
      periodLevelPoint J 3 ((g 0 0).val : ℤ) ((g 1 0).val : ℤ) :=
    periodLevelMatrixPoint_first J 3 _ g
  have e1 : awayPeriodLevelPoint p hp J 3 (by decide) h3p k (0,1) =
      periodLevelPoint J 3 ((g 0 1).val : ℤ) ((g 1 1).val : ℤ) :=
    periodLevelMatrixPoint_second J 3 _ g
  have hPo : addOrderOf (Affine.Point.some _ _ hP) = 3 := by
    rw [hp0]; unfold awayPeriodLevelPoint; rw [periodLevelMatrixPoint_three]
    exact residualPeriodPoint_order J g (1,0) (by decide)
  have hQo : addOrderOf (Affine.Point.some _ _ hQ) = 3 := by
    rw [hq0]; unfold awayPeriodLevelPoint; rw [periodLevelMatrixPoint_three]
    exact residualPeriodPoint_order J g (0,1) (by decide)
  have hne : x1 ≠ x0 := by
    obtain ⟨x0', y0', x1', y1', hP', hQ', hp', hq', hx'⟩ := residualPeriodPoints_affine J g
    have a0 : Affine.Point.some _ _ hP = Affine.Point.some _ _ hP' := by
      rw [hp0, hp']; unfold awayPeriodLevelPoint; rw [periodLevelMatrixPoint_three]
    have a1 : Affine.Point.some _ _ hQ = Affine.Point.some _ _ hQ' := by
      rw [hq0, hq']; unfold awayPeriodLevelPoint; rw [periodLevelMatrixPoint_three]
    rw [Affine.Point.some.injEq] at a0 a1
    rw [a0.1, a1.1]; exact hx'
  obtain ⟨hy, hd, hall⟩ := normalizing_values J _ _ _ _ phi V hP hQ (hp0.trans e0) (hq0.trans e1)
    hPo hQo hne hV h0x h0y h1x h1y
  have hc3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  refine ⟨hy, hd, ?_, ?_, hbase, ?_⟩
  · rw [← h1x]; exact (hall 3 _ _ x1 y1 hQ (hq0.trans e1)).1
  · rw [← h1y]; exact (hall 3 _ _ x1 y1 hQ (hq0.trans e1)).2
  have hN : 0 < i.val := by have := i.two_le; omega
  haveI : NeZero i.val := ⟨by omega⟩
  haveI : Nontrivial (ZMod i.val) := ZMod.nontrivial_iff.mpr (by have := i.two_le; omega)
  have hpts : ∀ col : Fin 2, ∃ (x y : ℂ) (h : (model J).toAffine.Nonsingular x y),
      Affine.Point.some _ _ h = periodLevelPoint J i.val ((C 0 col).val : ℤ) ((C 1 col).val : ℤ) := by
    intro col
    have hnz : periodLevelPoint J i.val ((C 0 col).val : ℤ) ((C 1 col).val : ℤ) ≠ 0 := by
      rw [ne_eq, periodLevelPoint_eq_zero_iff J i.val hN]
      rintro ⟨h0, h1⟩
      have z0 : C 0 col = 0 := by
        rw [← ZMod.val_eq_zero]
        have hl := ZMod.val_lt (C 0 col)
        obtain ⟨m, hm⟩ := h0
        have : (m : ℤ) = 0 := by
          by_contra hm0
          rcases lt_or_gt_of_ne hm0 with h | h <;> nlinarith
        rw [this, mul_zero] at hm; exact_mod_cast hm
      have z1 : C 1 col = 0 := by
        rw [← ZMod.val_eq_zero]
        have hl := ZMod.val_lt (C 1 col)
        obtain ⟨m, hm⟩ := h1
        have : (m : ℤ) = 0 := by
          by_contra hm0
          rcases lt_or_gt_of_ne hm0 with h | h <;> nlinarith
        rw [this, mul_zero] at hm; exact_mod_cast hm
      have hdet := (Matrix.GeneralLinearGroup.det C).isUnit
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two] at hdet
      fin_cases col
      · simp only [Fin.zero_eta] at z0 z1
        rw [z0, z1] at hdet; simp only [zero_mul, mul_zero, sub_zero, isUnit_zero_iff] at hdet; exact zero_ne_one hdet
      · simp only [Fin.mk_one] at z0 z1
        rw [z0, z1] at hdet; simp only [zero_mul, mul_zero, sub_zero, isUnit_zero_iff] at hdet; exact zero_ne_one hdet
    revert hnz
    cases periodLevelPoint J i.val ((C 0 col).val : ℤ) ((C 1 col).val : ℤ) with
    | zero => intro h; exact absurd rfl h
    | some x y h => intro _; exact ⟨x, y, h, rfl⟩
  obtain ⟨xa, ya, ha, hea⟩ := hpts 0
  obtain ⟨xb, yb, hb, heb⟩ := hpts 1
  have fa : Affine.Point.some _ _ ha =
      awayPeriodLevelPoint p hp J i.val (by have := i.two_le; omega) i.coprime k (1,0) := by
    rw [hea]; exact (periodLevelMatrixPoint_first J _ _ C).symm
  have fb : Affine.Point.some _ _ hb =
      awayPeriodLevelPoint p hp J i.val (by have := i.two_le; omega) i.coprime k (0,1) := by
    rw [heb]; exact (periodLevelMatrixPoint_second J _ _ C).symm
  obtain ⟨s1, s2⟩ := hfirst xa ya ha fa
  obtain ⟨s3, s4⟩ := hsecond xb yb hb fb
  obtain ⟨t1, t2⟩ := hall i.val _ _ xa ya ha hea
  obtain ⟨t3, t4⟩ := hall i.val _ _ xb yb hb heb
  exact ⟨s1.trans t1, s2.trans t2, s3.trans t3, s4.trans t4⟩

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.stageValue_explicit
