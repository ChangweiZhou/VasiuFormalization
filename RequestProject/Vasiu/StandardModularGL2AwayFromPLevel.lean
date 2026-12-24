import RequestProject.Vasiu.StandardModularAwayFromPIntegralSet
import RequestProject.Concrete.GeneralLinearHopf

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-!
# The integral `GL_2(A_f^p)` subgroup

For the standard represented `GL_2`, this module defines the subgroup of
away-from-`p` finite-adelic points whose matrix entries and inverse-matrix
entries are integral at every remaining finite place.  It proves that this is
a subgroup and that it is open for the coordinate-evaluation topology.
-/

namespace VasiuICM

open GeneralLinearCoordinate

variable {q : ℕ} {hq : q.Prime}

noncomputable abbrev GeneralLinearTwoAwayFromPGroup :=
  GeneralLinearCoordinate.affineGroup (Fin 2) ℚ

abbrev GeneralLinearTwoAwayFromPMatrixGroup :=
  Matrix.GeneralLinearGroup (Fin 2) (RationalAwayFromPAdeleRing q hq)

noncomputable abbrev generalLinearTwoAwayFromPPointTopology :
    TopologicalSpace
      (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing q hq)) :=
  AffineGroupHopf.Points.evaluationTopology
    GeneralLinearTwoAwayFromPGroup (RationalAwayFromPAdeleRing q hq)

namespace RationalAwayFromPIntegralSet

theorem mem_iff (x : (RationalAwayFromPAdeleRing q hq)) :
    x ∈ rationalAwayFromPIntegralSet q hq ↔
      ∀ v : RationalAwayFromPPlaces q,
        x v ∈ v.1.adicCompletionIntegers ℚ :=
  mem_rationalAwayFromPIntegralRange_iff q hq x

theorem zero_mem : (0 : (RationalAwayFromPAdeleRing q hq)) ∈ rationalAwayFromPIntegralSet q hq := by
  rw [mem_iff]
  intro v
  exact (v.1.adicCompletionIntegers ℚ).zero_mem

theorem one_mem : (1 : (RationalAwayFromPAdeleRing q hq)) ∈ rationalAwayFromPIntegralSet q hq := by
  rw [mem_iff]
  intro v
  exact (v.1.adicCompletionIntegers ℚ).one_mem

theorem add_mem {x y : (RationalAwayFromPAdeleRing q hq)}
    (hx : x ∈ rationalAwayFromPIntegralSet q hq)
    (hy : y ∈ rationalAwayFromPIntegralSet q hq) :
    x + y ∈ rationalAwayFromPIntegralSet q hq := by
  rw [mem_iff] at hx hy ⊢
  intro v
  exact (v.1.adicCompletionIntegers ℚ).add_mem (x v) (y v) (hx v) (hy v)

theorem mul_mem {x y : (RationalAwayFromPAdeleRing q hq)}
    (hx : x ∈ rationalAwayFromPIntegralSet q hq)
    (hy : y ∈ rationalAwayFromPIntegralSet q hq) :
    x * y ∈ rationalAwayFromPIntegralSet q hq := by
  rw [mem_iff] at hx hy ⊢
  intro v
  exact (v.1.adicCompletionIntegers ℚ).mul_mem (x v) (y v) (hx v) (hy v)

theorem ite_eq_mem (i j : Fin 2) :
    (if i = j then (1 : (RationalAwayFromPAdeleRing q hq)) else 0) ∈
      rationalAwayFromPIntegralSet q hq := by
  by_cases h : i = j
  · simp [h, one_mem]
  · simp [h, zero_mem]

theorem sum_fin_two_mem {f : Fin 2 → (RationalAwayFromPAdeleRing q hq)}
    (hf : ∀ i, f i ∈ rationalAwayFromPIntegralSet q hq) :
    (∑ i, f i) ∈ rationalAwayFromPIntegralSet q hq := by
  rw [Fin.sum_univ_two]
  exact add_mem (hf 0) (hf 1)

end RationalAwayFromPIntegralSet

/-- Matrix-level integrality for `GL_2(A_f)`: entries of the matrix and of its
inverse are integral finite adeles. -/
def generalLinearTwoAwayFromPMatrixIntegral
    (g : GeneralLinearTwoAwayFromPMatrixGroup (q := q) (hq := hq)) : Prop :=
  (∀ i j : Fin 2,
    (g : Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing q hq)) i j ∈
      rationalAwayFromPIntegralSet q hq) ∧
  (∀ i j : Fin 2,
    (((g⁻¹ : GeneralLinearTwoAwayFromPMatrixGroup (q := q) (hq := hq)) :
        Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing q hq)) i j) ∈
      rationalAwayFromPIntegralSet q hq)

theorem generalLinearTwoAwayFromPMatrixIntegral_one :
    generalLinearTwoAwayFromPMatrixIntegral
      (1 : GeneralLinearTwoAwayFromPMatrixGroup (q := q) (hq := hq)) := by
  constructor <;> intro i j
  · change (if i = j then (1 : (RationalAwayFromPAdeleRing q hq)) else 0) ∈
      rationalAwayFromPIntegralSet q hq
    exact RationalAwayFromPIntegralSet.ite_eq_mem i j
  · change (if i = j then (1 : (RationalAwayFromPAdeleRing q hq)) else 0) ∈
      rationalAwayFromPIntegralSet q hq
    exact RationalAwayFromPIntegralSet.ite_eq_mem i j

theorem generalLinearTwoAwayFromPMatrixIntegral_mul
    {g h : GeneralLinearTwoAwayFromPMatrixGroup (q := q) (hq := hq)}
    (hg : generalLinearTwoAwayFromPMatrixIntegral g)
    (hh : generalLinearTwoAwayFromPMatrixIntegral h) :
    generalLinearTwoAwayFromPMatrixIntegral (g * h) := by
  constructor
  · intro i j
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply]
    apply RationalAwayFromPIntegralSet.sum_fin_two_mem
    intro r
    exact RationalAwayFromPIntegralSet.mul_mem (hg.1 i r) (hh.1 r j)
  · intro i j
    rw [mul_inv_rev, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply]
    apply RationalAwayFromPIntegralSet.sum_fin_two_mem
    intro r
    exact RationalAwayFromPIntegralSet.mul_mem (hh.2 i r) (hg.2 r j)

theorem generalLinearTwoAwayFromPMatrixIntegral_inv
    {g : GeneralLinearTwoAwayFromPMatrixGroup (q := q) (hq := hq)}
    (hg : generalLinearTwoAwayFromPMatrixIntegral g) :
    generalLinearTwoAwayFromPMatrixIntegral g⁻¹ := by
  constructor
  · exact hg.2
  · simpa [generalLinearTwoAwayFromPMatrixIntegral] using! hg.1

/-- The matrix integral subgroup of `GL_2(A_f)`. -/
noncomputable def generalLinearTwoAwayFromPMatrixIntegralSubgroup :
    Subgroup (GeneralLinearTwoAwayFromPMatrixGroup (q := q) (hq := hq)) where
  carrier := {g | generalLinearTwoAwayFromPMatrixIntegral g}
  one_mem' := generalLinearTwoAwayFromPMatrixIntegral_one
  mul_mem' := by
    intro g h hg hh
    exact generalLinearTwoAwayFromPMatrixIntegral_mul hg hh
  inv_mem' := by
    intro g hg
    exact generalLinearTwoAwayFromPMatrixIntegral_inv hg

theorem generalLinearTwoAwayFromPPoint_entry
    (p : GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing q hq))
    (i j : Fin 2) :
    (((affineGroupPointsMulEquiv (Fin 2) ℚ p :
        GeneralLinearTwoAwayFromPMatrixGroup (q := q) (hq := hq)) :
          Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing q hq)) i j) =
      p (entry (Fin 2) ℚ i j) :=
  rfl

theorem generalLinearTwoAwayFromPPoint_inverse_entry
    (p : GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing q hq))
    (i j : Fin 2) :
    ((((affineGroupPointsMulEquiv (Fin 2) ℚ p :
        GeneralLinearTwoAwayFromPMatrixGroup (q := q) (hq := hq))⁻¹ :
          GeneralLinearTwoAwayFromPMatrixGroup (q := q) (hq := hq)) :
            Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing q hq)) i j) =
      p (HopfAlgebra.antipode ℚ (entry (Fin 2) ℚ i j)) := by
  have h := congrArg
    (fun M : GeneralLinearTwoAwayFromPMatrixGroup (q := q) (hq := hq) =>
      ((M : Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing q hq)) i j))
    (map_inv (affineGroupPointsMulEquiv (Fin 2) ℚ) p)
  calc
    ((((affineGroupPointsMulEquiv (Fin 2) ℚ p :
        GeneralLinearTwoAwayFromPMatrixGroup (q := q) (hq := hq))⁻¹ :
          GeneralLinearTwoAwayFromPMatrixGroup (q := q) (hq := hq)) :
            Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing q hq)) i j)
        = (((affineGroupPointsMulEquiv (Fin 2) ℚ
              (p⁻¹) : GeneralLinearTwoAwayFromPMatrixGroup (q := q) (hq := hq)) :
                Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing q hq)) i j) := h.symm
    _ = (p⁻¹ : GeneralLinearTwoAwayFromPGroup.Points
          (RationalAwayFromPAdeleRing q hq)) (entry (Fin 2) ℚ i j) := rfl
    _ = p (HopfAlgebra.antipode ℚ (entry (Fin 2) ℚ i j)) := by
      rw [AffineGroupHopf.Points.inv_apply]

/-- The represented-point integral subgroup `GL_2(A_f)`. -/
noncomputable def generalLinearTwoAwayFromPIntegralLevel :
    Subgroup (GeneralLinearTwoAwayFromPGroup.Points
      (RationalAwayFromPAdeleRing q hq)) :=
  Subgroup.comap
    (affineGroupPointsMulEquiv (Fin 2) ℚ).toMonoidHom
    (generalLinearTwoAwayFromPMatrixIntegralSubgroup (q := q) (hq := hq))

theorem mem_generalLinearTwoAwayFromPIntegralLevel_iff
    (p : GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing q hq)) :
    p ∈ generalLinearTwoAwayFromPIntegralLevel (q := q) (hq := hq) ↔
      (∀ i j : Fin 2, p (entry (Fin 2) ℚ i j) ∈
        rationalAwayFromPIntegralSet q hq) ∧
      (∀ i j : Fin 2,
        p (HopfAlgebra.antipode ℚ (entry (Fin 2) ℚ i j)) ∈
          rationalAwayFromPIntegralSet q hq) := by
  change generalLinearTwoAwayFromPMatrixIntegral
      ((affineGroupPointsMulEquiv (Fin 2) ℚ) p) ↔ _
  simp [generalLinearTwoAwayFromPMatrixIntegral, generalLinearTwoAwayFromPPoint_entry,
    generalLinearTwoAwayFromPPoint_inverse_entry]

/-- The actual represented `GL_2(A_f)` integral subgroup is open for the
explicit evaluation topology. -/
theorem generalLinearTwoAwayFromPIntegralLevel_isOpen :
    @IsOpen
      (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing q hq))
      generalLinearTwoAwayFromPPointTopology
      (generalLinearTwoAwayFromPIntegralLevel (q := q) (hq := hq) :
        Set (GeneralLinearTwoAwayFromPGroup.Points
          (RationalAwayFromPAdeleRing q hq))) := by
  letI : TopologicalSpace
      (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing q hq)) :=
    generalLinearTwoAwayFromPPointTopology
  rw [show
      (generalLinearTwoAwayFromPIntegralLevel (q := q) (hq := hq) :
        Set (GeneralLinearTwoAwayFromPGroup.Points
          (RationalAwayFromPAdeleRing q hq))) =
        {p |
          (∀ i j : Fin 2, p (entry (Fin 2) ℚ i j) ∈
            rationalAwayFromPIntegralSet q hq) ∧
          (∀ i j : Fin 2,
            p (HopfAlgebra.antipode ℚ (entry (Fin 2) ℚ i j)) ∈
              rationalAwayFromPIntegralSet q hq)} by
        ext p
        exact mem_generalLinearTwoAwayFromPIntegralLevel_iff p]
  -- Mathlib Dec 2026: a set of conjunctions no longer unfolds to an intersection by itself.
  rw [Set.setOf_and]
  apply IsOpen.inter
  · change IsOpen
      {p : GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing q hq) |
        ∀ i j : Fin 2, p (entry (Fin 2) ℚ i j) ∈
          rationalAwayFromPIntegralSet q hq}
    rw [show
        {p : GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing q hq) |
          ∀ i j : Fin 2, p (entry (Fin 2) ℚ i j) ∈
            rationalAwayFromPIntegralSet q hq} =
          (⋂ i : Fin 2, ⋂ j : Fin 2,
            {p : GeneralLinearTwoAwayFromPGroup.Points
                (RationalAwayFromPAdeleRing q hq) |
              p (entry (Fin 2) ℚ i j) ∈
                rationalAwayFromPIntegralSet q hq}) by
          ext p
          simp]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    exact (rationalAwayFromPIntegralSet_isOpen q hq).preimage
      (AffineGroupHopf.Points.evaluation_continuous
        GeneralLinearTwoAwayFromPGroup (RationalAwayFromPAdeleRing q hq)
        (entry (Fin 2) ℚ i j))
  · change IsOpen
      {p : GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing q hq) |
        ∀ i j : Fin 2,
          p (HopfAlgebra.antipode ℚ (entry (Fin 2) ℚ i j)) ∈
            rationalAwayFromPIntegralSet q hq}
    rw [show
        {p : GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing q hq) |
          ∀ i j : Fin 2,
            p (HopfAlgebra.antipode ℚ (entry (Fin 2) ℚ i j)) ∈
              rationalAwayFromPIntegralSet q hq} =
          (⋂ i : Fin 2, ⋂ j : Fin 2,
            {p : GeneralLinearTwoAwayFromPGroup.Points
                (RationalAwayFromPAdeleRing q hq) |
              p (HopfAlgebra.antipode ℚ (entry (Fin 2) ℚ i j)) ∈
                rationalAwayFromPIntegralSet q hq}) by
          ext p
          simp]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    exact (rationalAwayFromPIntegralSet_isOpen q hq).preimage
      (AffineGroupHopf.Points.evaluation_continuous
        GeneralLinearTwoAwayFromPGroup (RationalAwayFromPAdeleRing q hq)
        (HopfAlgebra.antipode ℚ (entry (Fin 2) ℚ i j)))

/-- The direct integral `GL₂(A_f^p)` level, packaged for the Target-M
carrier. -/
noncomputable def standardModularCoverAwayFromPIntegralLevel
    (p : ℕ) (hp : p.Prime) :
    AwayFromPLevel p hp GeneralLinearTwoAwayFromPGroup :=
  ⟨generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp)⟩

end VasiuICM
