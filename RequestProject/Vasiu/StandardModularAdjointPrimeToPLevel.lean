import RequestProject.Vasiu.StandardModularToricTargetPrimeToPLevel
import RequestProject.Vasiu.StandardModularAdjointLevels

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-!
# Prime-to-p principal levels for the modular adjoint group
-/

open scoped RestrictedProduct

namespace VasiuICM

open GeneralLinearCoordinate

namespace AwayFromPIntegralMultiple

theorem sum {p : ℕ} {hp : p.Prime} {N : ℕ}
    {ι : Type} [Fintype ι] {f : ι → RationalAwayFromPAdeleRing p hp}
    (hf : ∀ i, awayFromPIntegralMultiple p hp N (f i)) :
    awayFromPIntegralMultiple p hp N (∑ i, f i) := by
  classical
  simpa using!
    (Finset.sum_induction (s := Finset.univ) f
      (fun x => awayFromPIntegralMultiple p hp N x)
      (fun _ _ ha hb => add ha hb) (zero p hp N)
      (fun i _ => hf i))

end AwayFromPIntegralMultiple

noncomputable abbrev GeneralLinearThreeAwayFromPGroup :=
  GeneralLinearCoordinate.affineGroup (Fin 3) ℚ

abbrev GeneralLinearThreeAwayFromPMatrixGroup
    (p : ℕ) (hp : p.Prime) :=
  Matrix.GeneralLinearGroup (Fin 3) (RationalAwayFromPAdeleRing p hp)

def generalLinearThreeAwayFromPMatrixPrincipalCongruent
    (p : ℕ) (hp : p.Prime) (N : ℕ)
    (g : GeneralLinearThreeAwayFromPMatrixGroup p hp) : Prop :=
  ∀ i j : Fin 3,
    awayFromPIntegralMultiple p hp N
      ((g : Matrix (Fin 3) (Fin 3) (RationalAwayFromPAdeleRing p hp)) i j -
        if i = j then 1 else 0)

theorem generalLinearThreeAwayFromPMatrixPrincipalCongruent_one
    (p : ℕ) (hp : p.Prime) (N : ℕ) :
    generalLinearThreeAwayFromPMatrixPrincipalCongruent p hp N
      (1 : GeneralLinearThreeAwayFromPMatrixGroup p hp) := by
  intro i j
  change awayFromPIntegralMultiple p hp N
    ((if i = j then (1 : RationalAwayFromPAdeleRing p hp) else 0) -
      if i = j then 1 else 0)
  simpa using! AwayFromPIntegralMultiple.zero p hp N

theorem mem_awayIntegralSet_of_mem_integralRingHom_range
    {p : ℕ} {hp : p.Prime} {x : RationalAwayFromPAdeleRing p hp}
    (hx : x ∈ RingHom.range
      (StandardModularAdjointCompactness.AwayFromP.integralRingHom p hp)) :
    x ∈ rationalAwayFromPIntegralSet p hp := by
  rcases hx with ⟨a, rfl⟩
  exact ⟨a, rfl⟩

theorem generalLinearThreeAwayFromPMatrixPrincipalCongruent_mul
    {p : ℕ} {hp : p.Prime} {N : ℕ}
    {g h : GeneralLinearThreeAwayFromPMatrixGroup p hp}
    (hh_int : GeneralLinearIntegralCompactness.matrixIntegral
      (StandardModularAdjointCompactness.AwayFromP.integralRingHom p hp) h)
    (hg : generalLinearThreeAwayFromPMatrixPrincipalCongruent p hp N g)
    (hh : generalLinearThreeAwayFromPMatrixPrincipalCongruent p hp N h) :
    generalLinearThreeAwayFromPMatrixPrincipalCongruent p hp N (g * h) := by
  intro i j
  have hsum : awayFromPIntegralMultiple p hp N
      (∑ k : Fin 3,
        (((g : Matrix (Fin 3) (Fin 3) (RationalAwayFromPAdeleRing p hp)) i k -
            if i = k then 1 else 0) *
          (h : Matrix (Fin 3) (Fin 3) (RationalAwayFromPAdeleRing p hp)) k j)) := by
    apply AwayFromPIntegralMultiple.sum
    intro k
    exact AwayFromPIntegralMultiple.mul_right (hg i k)
      (mem_awayIntegralSet_of_mem_integralRingHom_range (hh_int.1 k j))
  have htotal := AwayFromPIntegralMultiple.add hsum (hh i j)
  convert htotal using 1
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply]
  classical
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  simp

theorem generalLinearThreeAwayFromPMatrixPrincipalCongruent_inv
    {p : ℕ} {hp : p.Prime} {N : ℕ}
    {g : GeneralLinearThreeAwayFromPMatrixGroup p hp}
    (hg_int : GeneralLinearIntegralCompactness.matrixIntegral
      (StandardModularAdjointCompactness.AwayFromP.integralRingHom p hp) g)
    (hg : generalLinearThreeAwayFromPMatrixPrincipalCongruent p hp N g) :
    generalLinearThreeAwayFromPMatrixPrincipalCongruent p hp N g⁻¹ := by
  intro i j
  have hsum : awayFromPIntegralMultiple p hp N
      (∑ k : Fin 3,
        (((g⁻¹ : GeneralLinearThreeAwayFromPMatrixGroup p hp) :
            Matrix (Fin 3) (Fin 3) (RationalAwayFromPAdeleRing p hp)) i k *
          ((g : Matrix (Fin 3) (Fin 3) (RationalAwayFromPAdeleRing p hp)) k j -
            if k = j then 1 else 0))) := by
    apply AwayFromPIntegralMultiple.sum
    intro k
    exact AwayFromPIntegralMultiple.mul_left
      (mem_awayIntegralSet_of_mem_integralRingHom_range (hg_int.2 i k))
      (hg k j)
  apply AwayFromPIntegralMultiple.neg at hsum
  convert hsum using 1
  have hinv_mul :
      ((g⁻¹ : GeneralLinearThreeAwayFromPMatrixGroup p hp) :
          Matrix (Fin 3) (Fin 3) (RationalAwayFromPAdeleRing p hp)) *
        (g : Matrix (Fin 3) (Fin 3) (RationalAwayFromPAdeleRing p hp)) = 1 :=
    Units.inv_mul g
  have hentry := congrArg
    (fun u : Matrix (Fin 3) (Fin 3) (RationalAwayFromPAdeleRing p hp) => u i j)
    hinv_mul
  change
    ((((g⁻¹ : GeneralLinearThreeAwayFromPMatrixGroup p hp) :
        Matrix (Fin 3) (Fin 3) (RationalAwayFromPAdeleRing p hp)) *
      (g : Matrix (Fin 3) (Fin 3) (RationalAwayFromPAdeleRing p hp))) i j) =
      (1 : Matrix (Fin 3) (Fin 3) (RationalAwayFromPAdeleRing p hp)) i j at hentry
  rw [Matrix.mul_apply] at hentry
  classical
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  simp [Matrix.one_apply] at hentry ⊢
  rw [hentry]

noncomputable def generalLinearThreeAwayFromPMatrixPrincipalLevel
    (p : ℕ) (hp : p.Prime) (N : ℕ) :
    Subgroup (GeneralLinearThreeAwayFromPMatrixGroup p hp) where
  carrier := {g |
    GeneralLinearIntegralCompactness.matrixIntegral
        (StandardModularAdjointCompactness.AwayFromP.integralRingHom p hp) g ∧
      generalLinearThreeAwayFromPMatrixPrincipalCongruent p hp N g}
  one_mem' := ⟨GeneralLinearIntegralCompactness.matrixIntegral_one _,
    generalLinearThreeAwayFromPMatrixPrincipalCongruent_one p hp N⟩
  mul_mem' := fun hg hh =>
    ⟨GeneralLinearIntegralCompactness.matrixIntegral_mul _ hg.1 hh.1,
      generalLinearThreeAwayFromPMatrixPrincipalCongruent_mul hh.1 hg.2 hh.2⟩
  inv_mem' := fun hg =>
    ⟨GeneralLinearIntegralCompactness.matrixIntegral_inv _ hg.1,
      generalLinearThreeAwayFromPMatrixPrincipalCongruent_inv hg.1 hg.2⟩

noncomputable def generalLinearThreeAwayFromPPrincipalLevel
    (p : ℕ) (hp : p.Prime) (N : ℕ) :
    Subgroup (GeneralLinearThreeAwayFromPGroup.Points
      (RationalAwayFromPAdeleRing p hp)) :=
  Subgroup.comap (affineGroupPointsMulEquiv (Fin 3) ℚ).toMonoidHom
    (generalLinearThreeAwayFromPMatrixPrincipalLevel p hp N)

def generalLinearThreeAwayFromPPrincipalCongruenceLocus
    (p : ℕ) (hp : p.Prime) (N : ℕ) :
    Set (GeneralLinearThreeAwayFromPGroup.Points
      (RationalAwayFromPAdeleRing p hp)) :=
  {g | ∀ i j : Fin 3,
    awayFromPIntegralMultiple p hp N
      (g (entry (Fin 3) ℚ i j) - if i = j then 1 else 0)}

theorem generalLinearThreeAwayFromPPrincipalLevel_coe
    (p : ℕ) (hp : p.Prime) (N : ℕ) :
    (generalLinearThreeAwayFromPPrincipalLevel p hp N : Set _) =
      (GeneralLinearIntegralCompactness.pointIntegralSubgroup
          (n := Fin 3)
          (StandardModularAdjointCompactness.AwayFromP.integralRingHom p hp) :
        Set _) ∩
      generalLinearThreeAwayFromPPrincipalCongruenceLocus p hp N := by
  rfl

theorem generalLinearThreeAwayFromPPrincipalCongruenceLocus_isOpen
    (p : ℕ) (hp : p.Prime) (N : ℕ) (hN : N ≠ 0) :
    @IsOpen
      (GeneralLinearThreeAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))
      (AffineGroupHopf.Points.evaluationTopology
        GeneralLinearThreeAwayFromPGroup (RationalAwayFromPAdeleRing p hp))
      (generalLinearThreeAwayFromPPrincipalCongruenceLocus p hp N) := by
  letI : TopologicalSpace
      (GeneralLinearThreeAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
    AffineGroupHopf.Points.evaluationTopology
      GeneralLinearThreeAwayFromPGroup (RationalAwayFromPAdeleRing p hp)
  rw [show generalLinearThreeAwayFromPPrincipalCongruenceLocus p hp N =
      (⋂ i : Fin 3, ⋂ j : Fin 3,
        {g : GeneralLinearThreeAwayFromPGroup.Points
            (RationalAwayFromPAdeleRing p hp) |
          g (entry (Fin 3) ℚ i j) - (if i = j then 1 else 0) ∈
            awayFromPIntegralMultipleSet p hp N}) by
      ext g
      simp [generalLinearThreeAwayFromPPrincipalCongruenceLocus,
        awayFromPIntegralMultipleSet]]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  exact (awayFromPIntegralMultipleSet_isOpen p hp N hN).preimage
    ((AffineGroupHopf.Points.evaluation_continuous
      GeneralLinearThreeAwayFromPGroup (RationalAwayFromPAdeleRing p hp)
      (entry (Fin 3) ℚ i j)).sub continuous_const)

theorem generalLinearThreeAwayFromPPrincipalCongruenceLocus_isClosed
    (p : ℕ) (hp : p.Prime) (N : ℕ) (hN : N ≠ 0) :
    @IsClosed
      (GeneralLinearThreeAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))
      (AffineGroupHopf.Points.evaluationTopology
        GeneralLinearThreeAwayFromPGroup (RationalAwayFromPAdeleRing p hp))
      (generalLinearThreeAwayFromPPrincipalCongruenceLocus p hp N) := by
  letI : TopologicalSpace
      (GeneralLinearThreeAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
    AffineGroupHopf.Points.evaluationTopology
      GeneralLinearThreeAwayFromPGroup (RationalAwayFromPAdeleRing p hp)
  rw [show generalLinearThreeAwayFromPPrincipalCongruenceLocus p hp N =
      (⋂ i : Fin 3, ⋂ j : Fin 3,
        {g : GeneralLinearThreeAwayFromPGroup.Points
            (RationalAwayFromPAdeleRing p hp) |
          g (entry (Fin 3) ℚ i j) - (if i = j then 1 else 0) ∈
            awayFromPIntegralMultipleSet p hp N}) by
      ext g
      simp [generalLinearThreeAwayFromPPrincipalCongruenceLocus,
        awayFromPIntegralMultipleSet]]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro j
  exact (awayFromPIntegralMultipleSet_isClosed p hp N hN).preimage
    ((AffineGroupHopf.Points.evaluation_continuous
      GeneralLinearThreeAwayFromPGroup (RationalAwayFromPAdeleRing p hp)
      (entry (Fin 3) ℚ i j)).sub continuous_const)

noncomputable local instance awayCoefficientRingT1
    (p : ℕ) (hp : p.Prime) :
    T1Space (RationalAwayFromPAdeleRing p hp) :=
  inferInstanceAs <| T1Space <|
    Πʳ v : RationalAwayFromPPlaces p,
      [v.1.adicCompletion ℚ, v.1.adicCompletionIntegers ℚ]

noncomputable local instance awayIntegralContinuousAdd
    (p : ℕ) (v : RationalAwayFromPPlaces p) :
    ContinuousAdd (v.1.adicCompletionIntegers ℚ) :=
  ⟨((continuous_subtype_val.comp continuous_fst).add
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

noncomputable local instance awayIntegralContinuousMul
    (p : ℕ) (v : RationalAwayFromPPlaces p) :
    ContinuousMul (v.1.adicCompletionIntegers ℚ) :=
  ⟨((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

noncomputable local instance awayIntegralIsTopologicalRing
    (p : ℕ) (v : RationalAwayFromPPlaces p) :
    IsTopologicalRing (v.1.adicCompletionIntegers ℚ) :=
  IsTopologicalSemiring.toIsTopologicalRing ⟨⟩

theorem generalLinearThreeAwayFromPIntegralLevel_isClosed
    (p : ℕ) (hp : p.Prime) :
    @IsClosed
      (GeneralLinearThreeAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))
      (AffineGroupHopf.Points.evaluationTopology
        GeneralLinearThreeAwayFromPGroup (RationalAwayFromPAdeleRing p hp))
      (GeneralLinearIntegralCompactness.pointIntegralSubgroup
          (n := Fin 3)
          (StandardModularAdjointCompactness.AwayFromP.integralRingHom p hp) :
        Set _) := by
  letI : TopologicalSpace
      (GeneralLinearThreeAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
    AffineGroupHopf.Points.evaluationTopology
      GeneralLinearThreeAwayFromPGroup (RationalAwayFromPAdeleRing p hp)
  have hRange : IsClosed (Set.range
      (StandardModularAdjointCompactness.AwayFromP.integralRingHom p hp)) := by
    change IsClosed (rationalAwayFromPIntegralSet p hp)
    exact RationalAwayFromPIntegralSet.isClosed p hp
  rw [show
      (GeneralLinearIntegralCompactness.pointIntegralSubgroup
          (n := Fin 3)
          (StandardModularAdjointCompactness.AwayFromP.integralRingHom p hp) :
        Set (GeneralLinearThreeAwayFromPGroup.Points
          (RationalAwayFromPAdeleRing p hp))) =
        {g |
          (∀ i j : Fin 3, g (entry (Fin 3) ℚ i j) ∈ Set.range
            (StandardModularAdjointCompactness.AwayFromP.integralRingHom p hp)) ∧
          (∀ i j : Fin 3,
            g (HopfAlgebra.antipode ℚ (entry (Fin 3) ℚ i j)) ∈ Set.range
              (StandardModularAdjointCompactness.AwayFromP.integralRingHom p hp))} by
        ext g
        exact GeneralLinearIntegralCompactness.mem_pointIntegralSubgroup_iff _ g]
  rw [Set.setOf_and]
  apply IsClosed.inter
  · change IsClosed
      {g : GeneralLinearThreeAwayFromPGroup.Points
          (RationalAwayFromPAdeleRing p hp) |
        ∀ i j : Fin 3, g (entry (Fin 3) ℚ i j) ∈ Set.range
          (StandardModularAdjointCompactness.AwayFromP.integralRingHom p hp)}
    rw [show
      {g : GeneralLinearThreeAwayFromPGroup.Points
          (RationalAwayFromPAdeleRing p hp) |
        ∀ i j : Fin 3, g (entry (Fin 3) ℚ i j) ∈ Set.range
          (StandardModularAdjointCompactness.AwayFromP.integralRingHom p hp)} =
      ⋂ i : Fin 3, ⋂ j : Fin 3,
      {g : GeneralLinearThreeAwayFromPGroup.Points
          (RationalAwayFromPAdeleRing p hp) |
        g (entry (Fin 3) ℚ i j) ∈ Set.range
          (StandardModularAdjointCompactness.AwayFromP.integralRingHom p hp)} by
      ext g
      simp]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      hRange.preimage (AffineGroupHopf.Points.evaluation_continuous
        GeneralLinearThreeAwayFromPGroup (RationalAwayFromPAdeleRing p hp)
        (entry (Fin 3) ℚ i j))
  · change IsClosed
      {g : GeneralLinearThreeAwayFromPGroup.Points
          (RationalAwayFromPAdeleRing p hp) |
        ∀ i j : Fin 3,
          g (HopfAlgebra.antipode ℚ (entry (Fin 3) ℚ i j)) ∈ Set.range
            (StandardModularAdjointCompactness.AwayFromP.integralRingHom p hp)}
    rw [show
      {g : GeneralLinearThreeAwayFromPGroup.Points
          (RationalAwayFromPAdeleRing p hp) |
        ∀ i j : Fin 3,
          g (HopfAlgebra.antipode ℚ (entry (Fin 3) ℚ i j)) ∈ Set.range
            (StandardModularAdjointCompactness.AwayFromP.integralRingHom p hp)} =
      ⋂ i : Fin 3, ⋂ j : Fin 3,
      {g : GeneralLinearThreeAwayFromPGroup.Points
          (RationalAwayFromPAdeleRing p hp) |
        g (HopfAlgebra.antipode ℚ (entry (Fin 3) ℚ i j)) ∈ Set.range
          (StandardModularAdjointCompactness.AwayFromP.integralRingHom p hp)} by
      ext g
      simp]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      hRange.preimage (AffineGroupHopf.Points.evaluation_continuous
        GeneralLinearThreeAwayFromPGroup (RationalAwayFromPAdeleRing p hp)
        (HopfAlgebra.antipode ℚ (entry (Fin 3) ℚ i j)))

theorem generalLinearThreeAwayFromPPrincipalLevel_isCompactOpen
    (p : ℕ) (hp : p.Prime) (N : ℕ) (hN : N ≠ 0) :
    @IsCompact
        (GeneralLinearThreeAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))
        (AffineGroupHopf.Points.evaluationTopology
          GeneralLinearThreeAwayFromPGroup (RationalAwayFromPAdeleRing p hp))
        (generalLinearThreeAwayFromPPrincipalLevel p hp N : Set _) ∧
      @IsOpen
        (GeneralLinearThreeAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))
        (AffineGroupHopf.Points.evaluationTopology
          GeneralLinearThreeAwayFromPGroup (RationalAwayFromPAdeleRing p hp))
        (generalLinearThreeAwayFromPPrincipalLevel p hp N : Set _) := by
  letI : TopologicalSpace
      (GeneralLinearThreeAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
    AffineGroupHopf.Points.evaluationTopology
      GeneralLinearThreeAwayFromPGroup (RationalAwayFromPAdeleRing p hp)
  rw [generalLinearThreeAwayFromPPrincipalLevel_coe]
  exact ⟨
    (GeneralLinearIntegralCompactness.pointIntegralSubgroup_isCompact
      (n := Fin 3)
      (StandardModularAdjointCompactness.AwayFromP.integralRingHom p hp)
      (StandardModularAdjointCompactness.AwayFromP.integralRingHom_injective p hp)
      (StandardModularAdjointCompactness.AwayFromP.integralRingHom_continuous p hp)).inter_right
        (generalLinearThreeAwayFromPPrincipalCongruenceLocus_isClosed p hp N hN),
    (GeneralLinearIntegralCompactness.pointIntegralSubgroup_isOpen
      (n := Fin 3)
      (StandardModularAdjointCompactness.AwayFromP.integralRingHom p hp)
      (StandardModularAdjointCompactness.AwayFromP.integralRingHom_range_isOpen p hp)).inter
        (generalLinearThreeAwayFromPPrincipalCongruenceLocus_isOpen p hp N hN)⟩

theorem sl2BasisEntry_mem_rationalAwayFromPIntegralSet
    {p : ℕ} {hp : p.Prime} (j : Fin 3) (r c : Fin 2) :
    (((GL2Adjoint.sl2CoordLinearEquiv
        (RationalAwayFromPAdeleRing p hp)).symm (Pi.single j 1)).1 r c) ∈
      rationalAwayFromPIntegralSet p hp := by
  exact mem_awayIntegralSet_of_mem_integralRingHom_range
    (GL2AdjointIntegral.sl2_basis_matrix_entry_mem
      (StandardModularAdjointCompactness.AwayFromP.integralRingHom p hp)
      j r c)

theorem adjointRepresentationAwayFromPMatrixPrincipalCongruent
    {p : ℕ} {hp : p.Prime} {N : ℕ}
    (g : GeneralLinearTwoAwayFromPMatrixGroup (q := p) (hq := hp))
    (hgInt : generalLinearTwoAwayFromPMatrixIntegral (q := p) (hq := hp) g)
    (hgCong : generalLinearTwoAwayFromPMatrixPrincipalCongruent p hp N g) :
    generalLinearThreeAwayFromPMatrixPrincipalCongruent p hp N
      (GL2Adjoint.representation (RationalAwayFromPAdeleRing p hp) g) := by
  let A := RationalAwayFromPAdeleRing p hp
  have hgInvCong : generalLinearTwoAwayFromPMatrixPrincipalCongruent p hp N g⁻¹ :=
    generalLinearTwoAwayFromPMatrixPrincipalCongruent_inv hgInt hgCong
  intro i j
  let Xj : GL2Adjoint.sl2 A :=
    (GL2Adjoint.sl2CoordLinearEquiv A).symm (Pi.single j 1)
  have hLeftFirst : ∀ r c : Fin 2,
      awayFromPIntegralMultiple p hp N
        (((((g : Matrix (Fin 2) (Fin 2) A) - 1) * Xj.1) r c)) := by
    intro r c
    rw [Matrix.mul_apply]
    apply AwayFromPIntegralMultiple.sum_fin_two
    intro k
    apply AwayFromPIntegralMultiple.mul_right
    · simpa [Matrix.one_apply] using! hgCong r k
    · exact sl2BasisEntry_mem_rationalAwayFromPIntegralSet j k c
  have hLeft : ∀ r c : Fin 2,
      awayFromPIntegralMultiple p hp N
        (((((g : Matrix (Fin 2) (Fin 2) A) - 1) * Xj.1) *
          ((g⁻¹ : GeneralLinearTwoAwayFromPMatrixGroup (q := p) (hq := hp)) :
            Matrix (Fin 2) (Fin 2) A)) r c) := by
    intro r c
    rw [Matrix.mul_apply]
    apply AwayFromPIntegralMultiple.sum_fin_two
    intro k
    exact AwayFromPIntegralMultiple.mul_right (hLeftFirst r k) (hgInt.2 k c)
  have hRight : ∀ r c : Fin 2,
      awayFromPIntegralMultiple p hp N
        ((Xj.1 *
          (((g⁻¹ : GeneralLinearTwoAwayFromPMatrixGroup (q := p) (hq := hp)) :
              Matrix (Fin 2) (Fin 2) A) - 1)) r c) := by
    intro r c
    rw [Matrix.mul_apply]
    apply AwayFromPIntegralMultiple.sum_fin_two
    intro k
    apply AwayFromPIntegralMultiple.mul_left
    · exact sl2BasisEntry_mem_rationalAwayFromPIntegralSet j r k
    · simpa [Matrix.one_apply] using! hgInvCong k c
  have hDifference : ∀ r c : Fin 2,
      awayFromPIntegralMultiple p hp N
        ((GL2Adjoint.conjugate g Xj).1 r c - Xj.1 r c) := by
    intro r c
    have hsum := AwayFromPIntegralMultiple.add (hLeft r c) (hRight r c)
    convert hsum using 1
    simp only [GL2Adjoint.conjugate]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
    rw [Matrix.sub_mul]
    simp only [Matrix.sub_apply]
    abel
  rw [GL2Adjoint.representation_apply_eq_coord]
  fin_cases i
  · fin_cases j <;>
      simpa [GL2Adjoint.sl2CoordLinearEquiv, Xj, Pi.single] using! hDifference 0 0
  · fin_cases j <;>
      simpa [GL2Adjoint.sl2CoordLinearEquiv, Xj, Pi.single] using! hDifference 0 1
  · fin_cases j <;>
      simpa [GL2Adjoint.sl2CoordLinearEquiv, Xj, Pi.single] using! hDifference 1 0

noncomputable def standardModularAdjointPrimeToPAwayFromPLevel
    (p : ℕ) (hp : p.Prime) (c : ModularPrincipalLevelIndex p) :
    AwayFromPLevel p hp ModularCurveShimura.adjointGroup :=
  ⟨Subgroup.comap
    (AffineGroupHopf.Hom.pointsMap
      (A := RationalAwayFromPAdeleRing p hp) GL2Adjoint.adjointImageInclusion)
    (generalLinearThreeAwayFromPPrincipalLevel p hp c.1)⟩

theorem generalLinearThreeAwayFromPPrincipalLevel_isClosed
    (p : ℕ) (hp : p.Prime) (N : ℕ) (hN : N ≠ 0) :
    @IsClosed
      (GeneralLinearThreeAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))
      (AffineGroupHopf.Points.evaluationTopology
        GeneralLinearThreeAwayFromPGroup (RationalAwayFromPAdeleRing p hp))
      (generalLinearThreeAwayFromPPrincipalLevel p hp N : Set _) := by
  letI : TopologicalSpace
      (GeneralLinearThreeAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
    AffineGroupHopf.Points.evaluationTopology
      GeneralLinearThreeAwayFromPGroup (RationalAwayFromPAdeleRing p hp)
  rw [generalLinearThreeAwayFromPPrincipalLevel_coe]
  exact (generalLinearThreeAwayFromPIntegralLevel_isClosed p hp).inter
    (generalLinearThreeAwayFromPPrincipalCongruenceLocus_isClosed p hp N hN)

theorem standardModularAdjointPrimeToPAwayFromPLevel_isCompactOpen
    (p : ℕ) (hp : p.Prime) (c : ModularPrincipalLevelIndex p) :
    (standardModularAdjointPrimeToPAwayFromPLevel p hp c).IsCompactOpen := by
  letI : TopologicalSpace
      (ModularCurveShimura.adjointGroup.Points
        (RationalAwayFromPAdeleRing p hp)) :=
    AffineGroupHopf.Points.evaluationTopology
      ModularCurveShimura.adjointGroup (RationalAwayFromPAdeleRing p hp)
  letI : TopologicalSpace
      (GeneralLinearThreeAwayFromPGroup.Points
        (RationalAwayFromPAdeleRing p hp)) :=
    AffineGroupHopf.Points.evaluationTopology
      GeneralLinearThreeAwayFromPGroup (RationalAwayFromPAdeleRing p hp)
  have hGL3 := generalLinearThreeAwayFromPPrincipalLevel_isCompactOpen
    p hp c.1 c.ne_zero
  constructor
  · change IsCompact
      ((AffineGroupHopf.Hom.pointsMap
        (A := RationalAwayFromPAdeleRing p hp) GL2Adjoint.adjointImageInclusion) ⁻¹'
        (generalLinearThreeAwayFromPPrincipalLevel p hp c.1 : Set _))
    exact
      (AffineGroupHopf.Hom.IsClosedImmersion.pointsMap_isClosedEmbedding_evaluationTopology
        GL2AdjointIntegralLevel.adjointImageInclusion_isClosedImmersion).isCompact_preimage
        hGL3.1
  · change IsOpen
      ((AffineGroupHopf.Hom.pointsMap
        (A := RationalAwayFromPAdeleRing p hp) GL2Adjoint.adjointImageInclusion) ⁻¹'
        (generalLinearThreeAwayFromPPrincipalLevel p hp c.1 : Set _))
    exact hGL3.2.preimage
      (AffineGroupHopf.Hom.pointsMap_continuous_evaluationTopology
        GL2Adjoint.adjointImageInclusion)

theorem standardModularCoverPrimeToPPrincipalLevel_mapsTo_adjoint
    (p : ℕ) (hp : p.Prime) (c : ModularPrincipalLevelIndex p) :
    (standardModularCoverPrimeToPPrincipalLevel p hp c).MapsTo
      (standardModularAdjointPrimeToPAwayFromPLevel p hp c)
      GL2Adjoint.adjointQuotient := by
  rintro y ⟨g, hg, rfl⟩
  change AffineGroupHopf.Hom.pointsMap
      (A := RationalAwayFromPAdeleRing p hp) GL2Adjoint.adjointImageInclusion
      (AffineGroupHopf.Hom.pointsMap
        (A := RationalAwayFromPAdeleRing p hp) GL2Adjoint.adjointQuotient g) ∈
    generalLinearThreeAwayFromPPrincipalLevel p hp c.1
  change generalLinearTwoAwayFromPMatrixIntegral (q := p) (hq := hp)
      (affineGroupPointsMulEquiv (Fin 2) ℚ g) ∧
    generalLinearTwoAwayFromPMatrixPrincipalCongruent p hp c.1
      (affineGroupPointsMulEquiv (Fin 2) ℚ g) at hg
  have hInt := GL2AdjointIntegral.representation_matrixIntegral
    (StandardModularAdjointCompactness.AwayFromP.integralRingHom p hp)
    (affineGroupPointsMulEquiv (Fin 2) ℚ g) hg.1
  have hCong := adjointRepresentationAwayFromPMatrixPrincipalCongruent
    (affineGroupPointsMulEquiv (Fin 2) ℚ g) hg.1 hg.2
  change GeneralLinearIntegralCompactness.matrixIntegral
      (StandardModularAdjointCompactness.AwayFromP.integralRingHom p hp)
      (affineGroupPointsMulEquiv (Fin 3) ℚ
        (AffineGroupHopf.Hom.pointsMap
          (A := RationalAwayFromPAdeleRing p hp) GL2Adjoint.adjointImageInclusion
          (AffineGroupHopf.Hom.pointsMap
            (A := RationalAwayFromPAdeleRing p hp) GL2Adjoint.adjointQuotient g))) ∧
    generalLinearThreeAwayFromPMatrixPrincipalCongruent p hp c.1
      (affineGroupPointsMulEquiv (Fin 3) ℚ
        (AffineGroupHopf.Hom.pointsMap
          (A := RationalAwayFromPAdeleRing p hp) GL2Adjoint.adjointImageInclusion
          (AffineGroupHopf.Hom.pointsMap
            (A := RationalAwayFromPAdeleRing p hp) GL2Adjoint.adjointQuotient g)))
  rw [← AffineGroupHopf.Hom.pointsMap_comp,
    GL2Adjoint.adjoint_factorization]
  rw [GL2Adjoint.pointsMap_adjointBialgHom_matrix]
  exact ⟨hInt, hCong⟩

noncomputable def adjointFiniteAdeleAwayRestrictionPointHom
    (p : ℕ) (hp : p.Prime) :
    ModularCurveShimura.adjointGroup.Points RationalFiniteAdeleRing →*
      ModularCurveShimura.adjointGroup.Points
        (RationalAwayFromPAdeleRing p hp) :=
  AffineGroupHopf.Points.mapAlg ModularCurveShimura.adjointGroup
    (rationalFiniteAdeleAwayRestrictionAlgHom p hp)

theorem adjointFiniteAdeleAwayRestrictionPointHom_continuous
    (p : ℕ) (hp : p.Prime) :
    @Continuous
      (ModularCurveShimura.adjointGroup.Points RationalFiniteAdeleRing)
      (ModularCurveShimura.adjointGroup.Points
        (RationalAwayFromPAdeleRing p hp))
      (AffineGroupHopf.Points.evaluationTopology
        ModularCurveShimura.adjointGroup RationalFiniteAdeleRing)
      (AffineGroupHopf.Points.evaluationTopology
        ModularCurveShimura.adjointGroup (RationalAwayFromPAdeleRing p hp))
      (adjointFiniteAdeleAwayRestrictionPointHom p hp) := by
  letI : TopologicalSpace
      (ModularCurveShimura.adjointGroup.Points RationalFiniteAdeleRing) :=
    AffineGroupHopf.Points.evaluationTopology
      ModularCurveShimura.adjointGroup RationalFiniteAdeleRing
  letI : TopologicalSpace
      (ModularCurveShimura.adjointGroup.Points
        (RationalAwayFromPAdeleRing p hp)) :=
    AffineGroupHopf.Points.evaluationTopology
      ModularCurveShimura.adjointGroup (RationalAwayFromPAdeleRing p hp)
  rw [continuous_induced_rng]
  exact continuous_pi fun x =>
    (rationalFiniteAdeleAwayRestriction_continuous p hp).comp
      (AffineGroupHopf.Points.evaluation_continuous
        ModularCurveShimura.adjointGroup RationalFiniteAdeleRing x)

noncomputable def standardModularAdjointPrimeToPFiniteAdelicLevel
    (p : ℕ) (hp : p.Prime) (c : ModularPrincipalLevelIndex p) :
    FiniteAdelicLevel ModularCurveShimura.adjointGroup :=
  ⟨standardModularAdjointFiniteAdelicLevel.subgroup ⊓
    Subgroup.comap (adjointFiniteAdeleAwayRestrictionPointHom p hp)
      (standardModularAdjointPrimeToPAwayFromPLevel p hp c).subgroup⟩

theorem standardModularAdjointPrimeToPFiniteAdelicLevel_isCompactOpen
    (p : ℕ) (hp : p.Prime) (c : ModularPrincipalLevelIndex p) :
    (standardModularAdjointPrimeToPFiniteAdelicLevel p hp c).IsCompactOpen := by
  letI : TopologicalSpace
      (ModularCurveShimura.adjointGroup.Points RationalFiniteAdeleRing) :=
    AffineGroupHopf.Points.evaluationTopology
      ModularCurveShimura.adjointGroup RationalFiniteAdeleRing
  letI : TopologicalSpace
      (ModularCurveShimura.adjointGroup.Points
        (RationalAwayFromPAdeleRing p hp)) :=
    AffineGroupHopf.Points.evaluationTopology
      ModularCurveShimura.adjointGroup (RationalAwayFromPAdeleRing p hp)
  letI : TopologicalSpace
      (GeneralLinearThreeAwayFromPGroup.Points
        (RationalAwayFromPAdeleRing p hp)) :=
    AffineGroupHopf.Points.evaluationTopology
      GeneralLinearThreeAwayFromPGroup (RationalAwayFromPAdeleRing p hp)
  have hAwayCompactOpen :=
    standardModularAdjointPrimeToPAwayFromPLevel_isCompactOpen p hp c
  have hAwayClosed : IsClosed
      ((standardModularAdjointPrimeToPAwayFromPLevel p hp c).subgroup :
        Set (ModularCurveShimura.adjointGroup.Points
          (RationalAwayFromPAdeleRing p hp))) := by
    change IsClosed
      ((AffineGroupHopf.Hom.pointsMap
        (A := RationalAwayFromPAdeleRing p hp) GL2Adjoint.adjointImageInclusion) ⁻¹'
        (generalLinearThreeAwayFromPPrincipalLevel p hp c.1 : Set _))
    exact (generalLinearThreeAwayFromPPrincipalLevel_isClosed
      p hp c.1 c.ne_zero).preimage
        (AffineGroupHopf.Hom.pointsMap_continuous_evaluationTopology
          GL2Adjoint.adjointImageInclusion)
  change IsCompact
      ((standardModularAdjointFiniteAdelicLevel.subgroup : Set _) ∩
        (adjointFiniteAdeleAwayRestrictionPointHom p hp) ⁻¹'
          ((standardModularAdjointPrimeToPAwayFromPLevel p hp c).subgroup : Set _)) ∧
    IsOpen
      ((standardModularAdjointFiniteAdelicLevel.subgroup : Set _) ∩
        (adjointFiniteAdeleAwayRestrictionPointHom p hp) ⁻¹'
          ((standardModularAdjointPrimeToPAwayFromPLevel p hp c).subgroup : Set _))
  exact ⟨
    standardModularAdjointFiniteAdelicLevel_isCompactOpen.1.inter_right
      (hAwayClosed.preimage
        (adjointFiniteAdeleAwayRestrictionPointHom_continuous p hp)),
    standardModularAdjointFiniteAdelicLevel_isCompactOpen.2.inter
      (hAwayCompactOpen.2.preimage
        (adjointFiniteAdeleAwayRestrictionPointHom_continuous p hp))⟩

theorem standardModularCoverPrimeToPFiniteAdelicLevel_mapsTo_adjoint
    (p : ℕ) (hp : p.Prime) (c : ModularPrincipalLevelIndex p) :
    (standardModularCoverPrimeToPFiniteAdelicLevel p hp c).MapsTo
      (standardModularAdjointPrimeToPFiniteAdelicLevel p hp c)
      GL2Adjoint.adjointQuotient := by
  rintro y ⟨g, hg, rfl⟩
  constructor
  · exact standardModularCoverFiniteAdelicLevel_mapsTo_adjoint
      ⟨g, hg.1, rfl⟩
  · have hAway := standardModularCoverPrimeToPPrincipalLevel_mapsTo_adjoint
      p hp c ⟨_, hg.2, rfl⟩
    convert hAway using 1
    -- Mathlib v4.31: `convert` leaves the definitional membership comparison.
    all_goals first
      | rfl
      | exact Iff.rfl
      | with_unfolding_all exact Iff.rfl

theorem toricTargetPrimeToPFiniteAdelicLevel_mapsTo_adjoint
    (p : ℕ) (hp : p.Prime) (c : ModularPrincipalLevelIndex p) :
    (toricTargetPrimeToPFiniteAdelicLevel p hp c).MapsTo
      (standardModularAdjointPrimeToPFiniteAdelicLevel p hp c)
      ModularCurveToricTarget.toAdjoint := by
  simpa [ModularCurveToricTarget.toAdjoint] using!
    FiniteAdelicLevel.mapsTo_comp
      (toricTargetPrimeToPFiniteAdelicLevel p hp c)
      (standardModularCoverPrimeToPFiniteAdelicLevel p hp c)
      (standardModularAdjointPrimeToPFiniteAdelicLevel p hp c)
      ModularCurveToricTarget.toCover GL2Adjoint.adjointQuotient
      (toricTargetPrimeToPFiniteAdelicLevel_mapsTo_cover p hp c)
      (standardModularCoverPrimeToPFiniteAdelicLevel_mapsTo_adjoint p hp c)

theorem toricTargetPrimeToPAwayFromPLevel_mapsTo_adjoint
    (p : ℕ) (hp : p.Prime) (c : ModularPrincipalLevelIndex p) :
    (toricTargetPrimeToPAwayFromPLevel p hp c).MapsTo
      (standardModularAdjointPrimeToPAwayFromPLevel p hp c)
      ModularCurveToricTarget.toAdjoint := by
  simpa [ModularCurveToricTarget.toAdjoint] using!
    AwayFromPLevel.mapsTo_comp
      (toricTargetPrimeToPAwayFromPLevel p hp c)
      (standardModularCoverPrimeToPPrincipalLevel p hp c)
      (standardModularAdjointPrimeToPAwayFromPLevel p hp c)
      ModularCurveToricTarget.toCover GL2Adjoint.adjointQuotient
      (toricTargetPrimeToPAwayFromPLevel_mapsTo_cover p hp c)
      (standardModularCoverPrimeToPPrincipalLevel_mapsTo_adjoint p hp c)

end VasiuICM
