import RequestProject.Vasiu.StandardModularGL2PrincipalLevelCompactness
import RequestProject.Vasiu.StandardModularGL2AwayFromPCompactness
import RequestProject.Vasiu.ModularCurveHodgeMorphism

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-!
# Prime-to-p principal levels for modular GL2

This module constructs the direct principal subgroup in `GL₂(A_f^p)` and the
assembled full finite-adelic level with integral `p`-component.
-/

open scoped RestrictedProduct
open IsDedekindDomain

namespace VasiuICM

open GeneralLinearCoordinate

namespace RationalAwayFromPIntegralSet

theorem neg_mem' {p : ℕ} {hp : p.Prime}
    {x : RationalAwayFromPAdeleRing p hp}
    (hx : x ∈ rationalAwayFromPIntegralSet p hp) :
    -x ∈ rationalAwayFromPIntegralSet p hp := by
  rw [mem_iff] at hx ⊢
  intro v
  exact (v.1.adicCompletionIntegers ℚ).neg_mem (x v) (hx v)

noncomputable def addSubgroup (p : ℕ) (hp : p.Prime) :
    AddSubgroup (RationalAwayFromPAdeleRing p hp) where
  carrier := rationalAwayFromPIntegralSet p hp
  zero_mem' := zero_mem
  add_mem' := add_mem
  neg_mem' := neg_mem'

theorem isClosed (p : ℕ) (hp : p.Prime) :
    IsClosed (rationalAwayFromPIntegralSet p hp) :=
  AddSubgroup.isClosed_of_isOpen (addSubgroup p hp)
    (rationalAwayFromPIntegralSet_isOpen p hp)

end RationalAwayFromPIntegralSet

/-- An away-from-`p` integral-adele multiple of `N`. -/
def awayFromPIntegralMultiple
    (p : ℕ) (hp : p.Prime) (N : ℕ)
    (x : RationalAwayFromPAdeleRing p hp) : Prop :=
  ∃ a : RationalAwayFromPAdeleRing p hp,
    a ∈ rationalAwayFromPIntegralSet p hp ∧
      x = (N : RationalAwayFromPAdeleRing p hp) * a

namespace AwayFromPIntegralMultiple

theorem zero (p : ℕ) (hp : p.Prime) (N : ℕ) :
    awayFromPIntegralMultiple p hp N 0 := by
  exact ⟨0, RationalAwayFromPIntegralSet.zero_mem, by simp⟩

theorem add {p : ℕ} {hp : p.Prime} {N : ℕ}
    {x y : RationalAwayFromPAdeleRing p hp}
    (hx : awayFromPIntegralMultiple p hp N x)
    (hy : awayFromPIntegralMultiple p hp N y) :
    awayFromPIntegralMultiple p hp N (x + y) := by
  rcases hx with ⟨a, ha, rfl⟩
  rcases hy with ⟨b, hb, rfl⟩
  exact ⟨a + b, RationalAwayFromPIntegralSet.add_mem ha hb, by ring⟩

theorem neg {p : ℕ} {hp : p.Prime} {N : ℕ}
    {x : RationalAwayFromPAdeleRing p hp}
    (hx : awayFromPIntegralMultiple p hp N x) :
    awayFromPIntegralMultiple p hp N (-x) := by
  rcases hx with ⟨a, ha, rfl⟩
  exact ⟨-a, RationalAwayFromPIntegralSet.neg_mem' ha, by ring⟩

theorem mul_left {p : ℕ} {hp : p.Prime} {N : ℕ}
    {x y : RationalAwayFromPAdeleRing p hp}
    (hx : x ∈ rationalAwayFromPIntegralSet p hp)
    (hy : awayFromPIntegralMultiple p hp N y) :
    awayFromPIntegralMultiple p hp N (x * y) := by
  rcases hy with ⟨a, ha, rfl⟩
  exact ⟨x * a, RationalAwayFromPIntegralSet.mul_mem hx ha, by ring⟩

theorem mul_right {p : ℕ} {hp : p.Prime} {N : ℕ}
    {x y : RationalAwayFromPAdeleRing p hp}
    (hx : awayFromPIntegralMultiple p hp N x)
    (hy : y ∈ rationalAwayFromPIntegralSet p hp) :
    awayFromPIntegralMultiple p hp N (x * y) := by
  simpa [mul_comm] using! mul_left hy hx

theorem sum_fin_two {p : ℕ} {hp : p.Prime} {N : ℕ}
    {f : Fin 2 → RationalAwayFromPAdeleRing p hp}
    (hf : ∀ i, awayFromPIntegralMultiple p hp N (f i)) :
    awayFromPIntegralMultiple p hp N (∑ i, f i) := by
  rw [Fin.sum_univ_two]
  exact add (hf 0) (hf 1)

end AwayFromPIntegralMultiple

/-- Matrix congruence to the identity modulo `N` away from `p`. -/
def generalLinearTwoAwayFromPMatrixPrincipalCongruent
    (p : ℕ) (hp : p.Prime) (N : ℕ)
    (g : GeneralLinearTwoAwayFromPMatrixGroup (q := p) (hq := hp)) : Prop :=
  ∀ i j : Fin 2,
    awayFromPIntegralMultiple p hp N
      ((g : Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing p hp)) i j -
        if i = j then 1 else 0)

theorem generalLinearTwoAwayFromPMatrixPrincipalCongruent_one
    (p : ℕ) (hp : p.Prime) (N : ℕ) :
    generalLinearTwoAwayFromPMatrixPrincipalCongruent p hp N
      (1 : GeneralLinearTwoAwayFromPMatrixGroup (q := p) (hq := hp)) := by
  intro i j
  change awayFromPIntegralMultiple p hp N
    ((if i = j then (1 : RationalAwayFromPAdeleRing p hp) else 0) -
      if i = j then 1 else 0)
  simpa using! AwayFromPIntegralMultiple.zero p hp N

theorem generalLinearTwoAwayFromPMatrixPrincipalCongruent_mul
    {p : ℕ} {hp : p.Prime} {N : ℕ}
    {g h : GeneralLinearTwoAwayFromPMatrixGroup (q := p) (hq := hp)}
    (hh_int : generalLinearTwoAwayFromPMatrixIntegral (q := p) (hq := hp) h)
    (hg : generalLinearTwoAwayFromPMatrixPrincipalCongruent p hp N g)
    (hh : generalLinearTwoAwayFromPMatrixPrincipalCongruent p hp N h) :
    generalLinearTwoAwayFromPMatrixPrincipalCongruent p hp N (g * h) := by
  intro i j
  have hsum : awayFromPIntegralMultiple p hp N
      (∑ k : Fin 2,
        (((g : Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing p hp)) i k -
            if i = k then 1 else 0) *
          (h : Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing p hp)) k j)) := by
    apply AwayFromPIntegralMultiple.sum_fin_two
    intro k
    exact AwayFromPIntegralMultiple.mul_right (hg i k) (hh_int.1 k j)
  have htotal := AwayFromPIntegralMultiple.add hsum (hh i j)
  convert htotal using 1
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two] <;> ring

theorem generalLinearTwoAwayFromPMatrixPrincipalCongruent_inv
    {p : ℕ} {hp : p.Prime} {N : ℕ}
    {g : GeneralLinearTwoAwayFromPMatrixGroup (q := p) (hq := hp)}
    (hg_int : generalLinearTwoAwayFromPMatrixIntegral (q := p) (hq := hp) g)
    (hg : generalLinearTwoAwayFromPMatrixPrincipalCongruent p hp N g) :
    generalLinearTwoAwayFromPMatrixPrincipalCongruent p hp N g⁻¹ := by
  intro i j
  have hsum : awayFromPIntegralMultiple p hp N
      (∑ k : Fin 2,
        (((g⁻¹ : GeneralLinearTwoAwayFromPMatrixGroup (q := p) (hq := hp)) :
            Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing p hp)) i k *
          ((g : Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing p hp)) k j -
            if k = j then 1 else 0))) := by
    apply AwayFromPIntegralMultiple.sum_fin_two
    intro k
    exact AwayFromPIntegralMultiple.mul_left (hg_int.2 i k) (hg k j)
  apply AwayFromPIntegralMultiple.neg at hsum
  convert hsum using 1
  have hinv_mul :
      ((g⁻¹ : GeneralLinearTwoAwayFromPMatrixGroup (q := p) (hq := hp)) :
          Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing p hp)) *
        (g : Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing p hp)) = 1 :=
    Units.inv_mul g
  have hentry := congrArg
    (fun u : Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing p hp) => u i j)
    hinv_mul
  change
    ((((g⁻¹ : GeneralLinearTwoAwayFromPMatrixGroup (q := p) (hq := hp)) :
          Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing p hp)) *
        (g : Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing p hp))) i j) =
      (1 : Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing p hp)) i j at hentry
  rw [Matrix.mul_apply] at hentry
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two] at hentry ⊢ <;> linear_combination hentry

/-- The matrix principal congruence subgroup in `GL₂(A_f^p)`. -/
def generalLinearTwoAwayFromPMatrixPrincipalLevel
    (p : ℕ) (hp : p.Prime) (N : ℕ) :
    Subgroup (GeneralLinearTwoAwayFromPMatrixGroup (q := p) (hq := hp)) where
  carrier := {g | generalLinearTwoAwayFromPMatrixIntegral (q := p) (hq := hp) g ∧
    generalLinearTwoAwayFromPMatrixPrincipalCongruent p hp N g}
  one_mem' := ⟨generalLinearTwoAwayFromPMatrixIntegral_one,
    generalLinearTwoAwayFromPMatrixPrincipalCongruent_one p hp N⟩
  mul_mem' := fun hg hh =>
    ⟨generalLinearTwoAwayFromPMatrixIntegral_mul hg.1 hh.1,
      generalLinearTwoAwayFromPMatrixPrincipalCongruent_mul hh.1 hg.2 hh.2⟩
  inv_mem' := fun hg =>
    ⟨generalLinearTwoAwayFromPMatrixIntegral_inv hg.1,
      generalLinearTwoAwayFromPMatrixPrincipalCongruent_inv hg.1 hg.2⟩

/-- The represented principal congruence subgroup `K^p(N)`. -/
noncomputable def generalLinearTwoAwayFromPPrincipalLevel
    (p : ℕ) (hp : p.Prime) (N : ℕ) :
    Subgroup (GeneralLinearTwoAwayFromPGroup.Points
      (RationalAwayFromPAdeleRing p hp)) :=
  Subgroup.comap
    (affineGroupPointsMulEquiv (Fin 2) ℚ).toMonoidHom
    (generalLinearTwoAwayFromPMatrixPrincipalLevel p hp N)

/-- The unit in `A_f^p` induced by a nonzero natural number. -/
noncomputable def awayFromPAdeleNatUnit
    (p : ℕ) (hp : p.Prime) (N : ℕ) (hN : N ≠ 0) :
    (RationalAwayFromPAdeleRing p hp)ˣ :=
  Units.map (algebraMap ℚ (RationalAwayFromPAdeleRing p hp)).toMonoidHom
    (Units.mk0 (N : ℚ) (by exact_mod_cast hN))

@[simp]
theorem coe_awayFromPAdeleNatUnit
    (p : ℕ) (hp : p.Prime) (N : ℕ) (hN : N ≠ 0) :
    (awayFromPAdeleNatUnit p hp N hN : RationalAwayFromPAdeleRing p hp) = N := by
  simp [awayFromPAdeleNatUnit]

def awayFromPIntegralMultipleSet
    (p : ℕ) (hp : p.Prime) (N : ℕ) :
    Set (RationalAwayFromPAdeleRing p hp) :=
  {x | awayFromPIntegralMultiple p hp N x}

def awayFromPIntegralMultipleAddSubgroup
    (p : ℕ) (hp : p.Prime) (N : ℕ) :
    AddSubgroup (RationalAwayFromPAdeleRing p hp) where
  carrier := awayFromPIntegralMultipleSet p hp N
  zero_mem' := AwayFromPIntegralMultiple.zero p hp N
  add_mem' := AwayFromPIntegralMultiple.add
  neg_mem' := AwayFromPIntegralMultiple.neg

theorem awayFromPIntegralMultipleSet_eq_image
    (p : ℕ) (hp : p.Prime) (N : ℕ) (hN : N ≠ 0) :
    awayFromPIntegralMultipleSet p hp N =
      (Homeomorph.smul (awayFromPAdeleNatUnit p hp N hN)) ''
        rationalAwayFromPIntegralSet p hp := by
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, by simp [Units.smul_def]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, by simp [Units.smul_def]⟩

theorem awayFromPIntegralMultipleSet_isOpen
    (p : ℕ) (hp : p.Prime) (N : ℕ) (hN : N ≠ 0) :
    IsOpen (awayFromPIntegralMultipleSet p hp N) := by
  rw [awayFromPIntegralMultipleSet_eq_image p hp N hN]
  exact (Homeomorph.smul (awayFromPAdeleNatUnit p hp N hN)).isOpenMap _
    (rationalAwayFromPIntegralSet_isOpen p hp)

theorem awayFromPIntegralMultipleSet_isClosed
    (p : ℕ) (hp : p.Prime) (N : ℕ) (hN : N ≠ 0) :
    IsClosed (awayFromPIntegralMultipleSet p hp N) := by
  exact AddSubgroup.isClosed_of_isOpen
    (awayFromPIntegralMultipleAddSubgroup p hp N)
    (awayFromPIntegralMultipleSet_isOpen p hp N hN)

def generalLinearTwoAwayFromPPrincipalCongruenceLocus
    (p : ℕ) (hp : p.Prime) (N : ℕ) :
    Set (GeneralLinearTwoAwayFromPGroup.Points
      (RationalAwayFromPAdeleRing p hp)) :=
  {g | ∀ i j : Fin 2,
    awayFromPIntegralMultiple p hp N
      (g (entry (Fin 2) ℚ i j) - if i = j then 1 else 0)}

theorem generalLinearTwoAwayFromPPrincipalLevel_coe
    (p : ℕ) (hp : p.Prime) (N : ℕ) :
    (generalLinearTwoAwayFromPPrincipalLevel p hp N :
        Set (GeneralLinearTwoAwayFromPGroup.Points
          (RationalAwayFromPAdeleRing p hp))) =
      (generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp) :
        Set (GeneralLinearTwoAwayFromPGroup.Points
          (RationalAwayFromPAdeleRing p hp))) ∩
      generalLinearTwoAwayFromPPrincipalCongruenceLocus p hp N := by
  ext g
  rfl

theorem generalLinearTwoAwayFromPIntegralLevel_isClosed'
    (p : ℕ) (hp : p.Prime) :
    @IsClosed
      (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))
      (generalLinearTwoAwayFromPPointTopology (q := p) (hq := hp))
      (generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp) :
        Set (GeneralLinearTwoAwayFromPGroup.Points
          (RationalAwayFromPAdeleRing p hp))) := by
  letI : TopologicalSpace
      (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
    generalLinearTwoAwayFromPPointTopology (q := p) (hq := hp)
  rw [show
      (generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp) :
        Set (GeneralLinearTwoAwayFromPGroup.Points
          (RationalAwayFromPAdeleRing p hp))) =
        {g |
          (∀ i j : Fin 2, g (entry (Fin 2) ℚ i j) ∈
            rationalAwayFromPIntegralSet p hp) ∧
          (∀ i j : Fin 2,
            g (HopfAlgebra.antipode ℚ (entry (Fin 2) ℚ i j)) ∈
              rationalAwayFromPIntegralSet p hp)} by
        ext g
        exact mem_generalLinearTwoAwayFromPIntegralLevel_iff g]
  -- Mathlib Dec 2026: a set of conjunctions no longer unfolds to an intersection by itself.
  rw [Set.setOf_and]
  apply IsClosed.inter
  · change IsClosed
      {g : GeneralLinearTwoAwayFromPGroup.Points
          (RationalAwayFromPAdeleRing p hp) |
        ∀ i j : Fin 2, g (entry (Fin 2) ℚ i j) ∈
          rationalAwayFromPIntegralSet p hp}
    rw [show
      {g : GeneralLinearTwoAwayFromPGroup.Points
          (RationalAwayFromPAdeleRing p hp) |
        ∀ i j : Fin 2, g (entry (Fin 2) ℚ i j) ∈
          rationalAwayFromPIntegralSet p hp} =
        (⋂ i : Fin 2, ⋂ j : Fin 2,
          {g | g (entry (Fin 2) ℚ i j) ∈
            rationalAwayFromPIntegralSet p hp}) by
          ext g
          simp]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro j
    exact (RationalAwayFromPIntegralSet.isClosed p hp).preimage
      (AffineGroupHopf.Points.evaluation_continuous
        GeneralLinearTwoAwayFromPGroup (RationalAwayFromPAdeleRing p hp)
        (entry (Fin 2) ℚ i j))
  · change IsClosed
      {g : GeneralLinearTwoAwayFromPGroup.Points
          (RationalAwayFromPAdeleRing p hp) |
        ∀ i j : Fin 2,
          g (HopfAlgebra.antipode ℚ (entry (Fin 2) ℚ i j)) ∈
            rationalAwayFromPIntegralSet p hp}
    rw [show
      {g : GeneralLinearTwoAwayFromPGroup.Points
          (RationalAwayFromPAdeleRing p hp) |
        ∀ i j : Fin 2,
          g (HopfAlgebra.antipode ℚ (entry (Fin 2) ℚ i j)) ∈
            rationalAwayFromPIntegralSet p hp} =
        (⋂ i : Fin 2, ⋂ j : Fin 2,
          {g | g (HopfAlgebra.antipode ℚ (entry (Fin 2) ℚ i j)) ∈
            rationalAwayFromPIntegralSet p hp}) by
          ext g
          simp]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro j
    exact (RationalAwayFromPIntegralSet.isClosed p hp).preimage
      (AffineGroupHopf.Points.evaluation_continuous
        GeneralLinearTwoAwayFromPGroup (RationalAwayFromPAdeleRing p hp)
        (HopfAlgebra.antipode ℚ (entry (Fin 2) ℚ i j)))

theorem generalLinearTwoAwayFromPPrincipalCongruenceLocus_isOpen
    (p : ℕ) (hp : p.Prime) (N : ℕ) (hN : N ≠ 0) :
    @IsOpen
      (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))
      (generalLinearTwoAwayFromPPointTopology (q := p) (hq := hp))
      (generalLinearTwoAwayFromPPrincipalCongruenceLocus p hp N) := by
  letI : TopologicalSpace
      (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
    generalLinearTwoAwayFromPPointTopology (q := p) (hq := hp)
  rw [show generalLinearTwoAwayFromPPrincipalCongruenceLocus p hp N =
      (⋂ i : Fin 2, ⋂ j : Fin 2,
        {g : GeneralLinearTwoAwayFromPGroup.Points
            (RationalAwayFromPAdeleRing p hp) |
          g (entry (Fin 2) ℚ i j) - (if i = j then 1 else 0) ∈
            awayFromPIntegralMultipleSet p hp N}) by
      ext g
      simp [generalLinearTwoAwayFromPPrincipalCongruenceLocus,
        awayFromPIntegralMultipleSet]]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  exact (awayFromPIntegralMultipleSet_isOpen p hp N hN).preimage
    ((AffineGroupHopf.Points.evaluation_continuous
      GeneralLinearTwoAwayFromPGroup (RationalAwayFromPAdeleRing p hp)
      (entry (Fin 2) ℚ i j)).sub continuous_const)

theorem generalLinearTwoAwayFromPPrincipalCongruenceLocus_isClosed
    (p : ℕ) (hp : p.Prime) (N : ℕ) (hN : N ≠ 0) :
    @IsClosed
      (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))
      (generalLinearTwoAwayFromPPointTopology (q := p) (hq := hp))
      (generalLinearTwoAwayFromPPrincipalCongruenceLocus p hp N) := by
  letI : TopologicalSpace
      (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
    generalLinearTwoAwayFromPPointTopology (q := p) (hq := hp)
  rw [show generalLinearTwoAwayFromPPrincipalCongruenceLocus p hp N =
      (⋂ i : Fin 2, ⋂ j : Fin 2,
        {g : GeneralLinearTwoAwayFromPGroup.Points
            (RationalAwayFromPAdeleRing p hp) |
          g (entry (Fin 2) ℚ i j) - (if i = j then 1 else 0) ∈
            awayFromPIntegralMultipleSet p hp N}) by
      ext g
      simp [generalLinearTwoAwayFromPPrincipalCongruenceLocus,
        awayFromPIntegralMultipleSet]]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro j
  exact (awayFromPIntegralMultipleSet_isClosed p hp N hN).preimage
    ((AffineGroupHopf.Points.evaluation_continuous
      GeneralLinearTwoAwayFromPGroup (RationalAwayFromPAdeleRing p hp)
      (entry (Fin 2) ℚ i j)).sub continuous_const)

theorem generalLinearTwoAwayFromPPrincipalLevel_isCompactOpen
    (p : ℕ) (hp : p.Prime) (N : ℕ) (hN : N ≠ 0) :
    AwayFromPLevel.IsCompactOpen
      (⟨generalLinearTwoAwayFromPPrincipalLevel p hp N⟩ :
        AwayFromPLevel p hp GeneralLinearTwoAwayFromPGroup) := by
  letI : TopologicalSpace
      (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
    generalLinearTwoAwayFromPPointTopology (q := p) (hq := hp)
  constructor
  · change IsCompact
      (generalLinearTwoAwayFromPPrincipalLevel p hp N :
        Set (GeneralLinearTwoAwayFromPGroup.Points
          (RationalAwayFromPAdeleRing p hp)))
    rw [generalLinearTwoAwayFromPPrincipalLevel_coe]
    exact (generalLinearTwoAwayFromPIntegralLevel_isCompact p hp).inter_right
      (generalLinearTwoAwayFromPPrincipalCongruenceLocus_isClosed p hp N hN)
  · change IsOpen
      (generalLinearTwoAwayFromPPrincipalLevel p hp N :
        Set (GeneralLinearTwoAwayFromPGroup.Points
          (RationalAwayFromPAdeleRing p hp)))
    rw [generalLinearTwoAwayFromPPrincipalLevel_coe]
    exact generalLinearTwoAwayFromPIntegralLevel_isOpen.inter
      (generalLinearTwoAwayFromPPrincipalCongruenceLocus_isOpen p hp N hN)

/-- The actual direct prime-to-`p` principal level `K^p(N)`. -/
noncomputable def standardModularCoverPrimeToPPrincipalLevel
    (p : ℕ) (hp : p.Prime) (c : ModularPrincipalLevelIndex p) :
    AwayFromPLevel p hp ModularCurveShimura.rationalGroup :=
  ⟨generalLinearTwoAwayFromPPrincipalLevel p hp c.1⟩

theorem standardModularCoverPrimeToPPrincipalLevel_isCompactOpen
    (p : ℕ) (hp : p.Prime) (c : ModularPrincipalLevelIndex p) :
    (standardModularCoverPrimeToPPrincipalLevel p hp c).IsCompactOpen := by
  simpa [standardModularCoverPrimeToPPrincipalLevel] using!
    generalLinearTwoAwayFromPPrincipalLevel_isCompactOpen p hp c.1 c.ne_zero

/-- Restriction from full finite adeles to the factors away from `p` is
continuous. -/
theorem rationalFiniteAdeleAwayRestriction_continuous
    (p : ℕ) (hp : p.Prime) :
    Continuous (rationalFiniteAdeleAwayRestriction p hp) := by
  exact RestrictedProduct.mapAlong_continuous
    (fun v : HeightOneSpectrum ℤ => v.adicCompletion ℚ)
    (fun v : RationalAwayFromPPlaces p => v.1.adicCompletion ℚ)
    (fun v : RationalAwayFromPPlaces p => v.1)
    Subtype.val_injective.tendsto_cofinite
    (fun v => RingHom.id (v.1.adicCompletion ℚ))
    (Filter.Eventually.of_forall fun _ _ h => h)
    (fun _ => continuous_id)

noncomputable def generalLinearTwoFiniteAdeleAwayRestrictionPointHom
    (p : ℕ) (hp : p.Prime) :
    GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing →*
      GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp) :=
  AffineGroupHopf.Points.mapAlg GeneralLinearTwoFiniteAdeleGroup
    (rationalFiniteAdeleAwayRestrictionAlgHom p hp)

theorem generalLinearTwoFiniteAdeleAwayRestrictionPointHom_continuous
    (p : ℕ) (hp : p.Prime) :
    @Continuous
      (GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing)
      (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))
      generalLinearTwoFiniteAdelePointTopology
      (generalLinearTwoAwayFromPPointTopology (q := p) (hq := hp))
      (generalLinearTwoFiniteAdeleAwayRestrictionPointHom p hp) := by
  letI : TopologicalSpace
      (GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing) :=
    generalLinearTwoFiniteAdelePointTopology
  letI : TopologicalSpace
      (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
    generalLinearTwoAwayFromPPointTopology (q := p) (hq := hp)
  rw [continuous_induced_rng]
  exact continuous_pi fun x =>
    (rationalFiniteAdeleAwayRestriction_continuous p hp).comp
      (AffineGroupHopf.Points.evaluation_continuous
        GeneralLinearTwoFiniteAdeleGroup RationalFiniteAdeleRing x)

/-- The full level with hyperspecial integral `p`-component and principal
level `K^p(N)` away from `p`. -/
noncomputable def generalLinearTwoPrimeToPAssembledPrincipalLevel
    (p : ℕ) (hp : p.Prime) (N : ℕ) :
    Subgroup (GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing) :=
  generalLinearTwoFiniteAdeleIntegralLevel ⊓
    Subgroup.comap (generalLinearTwoFiniteAdeleAwayRestrictionPointHom p hp)
      (generalLinearTwoAwayFromPPrincipalLevel p hp N)

theorem generalLinearTwoPrimeToPAssembledPrincipalLevel_coe
    (p : ℕ) (hp : p.Prime) (N : ℕ) :
    (generalLinearTwoPrimeToPAssembledPrincipalLevel p hp N :
        Set (GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing)) =
      (generalLinearTwoFiniteAdeleIntegralLevel :
        Set (GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing)) ∩
      (generalLinearTwoFiniteAdeleAwayRestrictionPointHom p hp) ⁻¹'
        (generalLinearTwoAwayFromPPrincipalLevel p hp N :
          Set (GeneralLinearTwoAwayFromPGroup.Points
            (RationalAwayFromPAdeleRing p hp))) := by
  rfl

theorem generalLinearTwoPrimeToPAssembledPrincipalLevel_isCompactOpen
    (p : ℕ) (hp : p.Prime) (N : ℕ) (hN : N ≠ 0) :
    FiniteAdelicLevel.IsCompactOpen
      (⟨generalLinearTwoPrimeToPAssembledPrincipalLevel p hp N⟩ :
        FiniteAdelicLevel GeneralLinearTwoFiniteAdeleGroup) := by
  letI : TopologicalSpace
      (GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing) :=
    generalLinearTwoFiniteAdelePointTopology
  letI : TopologicalSpace
      (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
    generalLinearTwoAwayFromPPointTopology (q := p) (hq := hp)
  have hAwayOpen : IsOpen
      (generalLinearTwoAwayFromPPrincipalLevel p hp N :
        Set (GeneralLinearTwoAwayFromPGroup.Points
          (RationalAwayFromPAdeleRing p hp))) := by
    rw [generalLinearTwoAwayFromPPrincipalLevel_coe]
    exact generalLinearTwoAwayFromPIntegralLevel_isOpen.inter
      (generalLinearTwoAwayFromPPrincipalCongruenceLocus_isOpen p hp N hN)
  have hAwayClosed : IsClosed
      (generalLinearTwoAwayFromPPrincipalLevel p hp N :
        Set (GeneralLinearTwoAwayFromPGroup.Points
          (RationalAwayFromPAdeleRing p hp))) := by
    rw [generalLinearTwoAwayFromPPrincipalLevel_coe]
    exact (generalLinearTwoAwayFromPIntegralLevel_isClosed' p hp).inter
      (generalLinearTwoAwayFromPPrincipalCongruenceLocus_isClosed p hp N hN)
  constructor
  · change IsCompact
      (generalLinearTwoPrimeToPAssembledPrincipalLevel p hp N :
        Set (GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing))
    rw [generalLinearTwoPrimeToPAssembledPrincipalLevel_coe]
    exact generalLinearTwoFiniteAdeleIntegralLevel_isCompact.inter_right
      (hAwayClosed.preimage
        (generalLinearTwoFiniteAdeleAwayRestrictionPointHom_continuous p hp))
  · change IsOpen
      (generalLinearTwoPrimeToPAssembledPrincipalLevel p hp N :
        Set (GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing))
    rw [generalLinearTwoPrimeToPAssembledPrincipalLevel_coe]
    exact generalLinearTwoFiniteAdeleIntegralLevel_isOpen.inter
      (hAwayOpen.preimage
        (generalLinearTwoFiniteAdeleAwayRestrictionPointHom_continuous p hp))

/-- The production full level `H_p K^p(N)`. -/
noncomputable def standardModularCoverPrimeToPFiniteAdelicLevel
    (p : ℕ) (hp : p.Prime) (c : ModularPrincipalLevelIndex p) :
    FiniteAdelicLevel ModularCurveShimura.rationalGroup :=
  ⟨generalLinearTwoPrimeToPAssembledPrincipalLevel p hp c.1⟩

theorem standardModularCoverPrimeToPFiniteAdelicLevel_isCompactOpen
    (p : ℕ) (hp : p.Prime) (c : ModularPrincipalLevelIndex p) :
    (standardModularCoverPrimeToPFiniteAdelicLevel p hp c).IsCompactOpen := by
  simpa [standardModularCoverPrimeToPFiniteAdelicLevel] using!
    generalLinearTwoPrimeToPAssembledPrincipalLevel_isCompactOpen
      p hp c.1 c.ne_zero

theorem standardModularCoverPrimeToPFiniteAdelicLevel_restrictsTo
    (p : ℕ) (hp : p.Prime) (c : ModularPrincipalLevelIndex p) :
    ((standardModularCoverPrimeToPFiniteAdelicLevel p hp c).awayRestriction p hp).subgroup ≤
      (standardModularCoverPrimeToPPrincipalLevel p hp c).subgroup := by
  rintro y ⟨x, hx, rfl⟩
  exact hx.2

end VasiuICM
