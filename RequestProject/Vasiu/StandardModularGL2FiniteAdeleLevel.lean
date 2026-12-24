import RequestProject.Vasiu.StandardModularPointTopology
import RequestProject.Concrete.GeneralLinearHopf

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-!
# The integral `GL_2(A_f)` subgroup

This module upgrades the finite-adele ring-level integral locus to the first
actual represented group-point level on the M1 path.  For the standard
represented `GL_2`, it defines the subgroup of finite-adele points whose matrix
entries and inverse-matrix entries are integral finite adeles.  It proves this
is a subgroup and proves that it is open for the explicit evaluation topology
on represented point spaces.

Compactness is intentionally not claimed here.  The pinned Mathlib snapshot
does not synthesize compactness for the full product of local integer rings,
so compactness remains the next local-field/product theorem to prove.
-/

namespace VasiuICM

open GeneralLinearCoordinate

noncomputable abbrev GeneralLinearTwoFiniteAdeleGroup :=
  GeneralLinearCoordinate.affineGroup (Fin 2) ℚ

abbrev GeneralLinearTwoFiniteAdeleMatrixGroup :=
  Matrix.GeneralLinearGroup (Fin 2) RationalFiniteAdeleRing

noncomputable abbrev generalLinearTwoFiniteAdelePointTopology :
    TopologicalSpace
      (GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing) :=
  AffineGroupHopf.Points.evaluationTopology
    GeneralLinearTwoFiniteAdeleGroup RationalFiniteAdeleRing

namespace RationalFiniteAdeleIntegralSet

theorem mem_iff (x : RationalFiniteAdeleRing) :
    x ∈ rationalFiniteAdeleIntegralSet ↔
      ∀ v : IsDedekindDomain.HeightOneSpectrum ℤ,
        x v ∈ v.adicCompletionIntegers ℚ :=
  mem_rationalFiniteAdeleIntegralRange_iff x

theorem zero_mem : (0 : RationalFiniteAdeleRing) ∈ rationalFiniteAdeleIntegralSet := by
  rw [mem_iff]
  intro v
  exact (v.adicCompletionIntegers ℚ).zero_mem

theorem one_mem : (1 : RationalFiniteAdeleRing) ∈ rationalFiniteAdeleIntegralSet := by
  rw [mem_iff]
  intro v
  exact (v.adicCompletionIntegers ℚ).one_mem

theorem add_mem {x y : RationalFiniteAdeleRing}
    (hx : x ∈ rationalFiniteAdeleIntegralSet)
    (hy : y ∈ rationalFiniteAdeleIntegralSet) :
    x + y ∈ rationalFiniteAdeleIntegralSet := by
  rw [mem_iff] at hx hy ⊢
  intro v
  exact (v.adicCompletionIntegers ℚ).add_mem (x v) (y v) (hx v) (hy v)

theorem mul_mem {x y : RationalFiniteAdeleRing}
    (hx : x ∈ rationalFiniteAdeleIntegralSet)
    (hy : y ∈ rationalFiniteAdeleIntegralSet) :
    x * y ∈ rationalFiniteAdeleIntegralSet := by
  rw [mem_iff] at hx hy ⊢
  intro v
  exact (v.adicCompletionIntegers ℚ).mul_mem (x v) (y v) (hx v) (hy v)

theorem ite_eq_mem (i j : Fin 2) :
    (if i = j then (1 : RationalFiniteAdeleRing) else 0) ∈
      rationalFiniteAdeleIntegralSet := by
  by_cases h : i = j
  · simp [h, one_mem]
  · simp [h, zero_mem]

theorem sum_fin_two_mem {f : Fin 2 → RationalFiniteAdeleRing}
    (hf : ∀ i, f i ∈ rationalFiniteAdeleIntegralSet) :
    (∑ i, f i) ∈ rationalFiniteAdeleIntegralSet := by
  rw [Fin.sum_univ_two]
  exact add_mem (hf 0) (hf 1)

end RationalFiniteAdeleIntegralSet

/-- Matrix-level integrality for `GL_2(A_f)`: entries of the matrix and of its
inverse are integral finite adeles. -/
def generalLinearTwoMatrixIntegral
    (g : GeneralLinearTwoFiniteAdeleMatrixGroup) : Prop :=
  (∀ i j : Fin 2,
    (g : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) i j ∈
      rationalFiniteAdeleIntegralSet) ∧
  (∀ i j : Fin 2,
    (((g⁻¹ : GeneralLinearTwoFiniteAdeleMatrixGroup) :
        Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) i j) ∈
      rationalFiniteAdeleIntegralSet)

theorem generalLinearTwoMatrixIntegral_one :
    generalLinearTwoMatrixIntegral
      (1 : GeneralLinearTwoFiniteAdeleMatrixGroup) := by
  constructor <;> intro i j
  · change (if i = j then (1 : RationalFiniteAdeleRing) else 0) ∈
      rationalFiniteAdeleIntegralSet
    exact RationalFiniteAdeleIntegralSet.ite_eq_mem i j
  · change (if i = j then (1 : RationalFiniteAdeleRing) else 0) ∈
      rationalFiniteAdeleIntegralSet
    exact RationalFiniteAdeleIntegralSet.ite_eq_mem i j

theorem generalLinearTwoMatrixIntegral_mul
    {g h : GeneralLinearTwoFiniteAdeleMatrixGroup}
    (hg : generalLinearTwoMatrixIntegral g)
    (hh : generalLinearTwoMatrixIntegral h) :
    generalLinearTwoMatrixIntegral (g * h) := by
  constructor
  · intro i j
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply]
    apply RationalFiniteAdeleIntegralSet.sum_fin_two_mem
    intro r
    exact RationalFiniteAdeleIntegralSet.mul_mem (hg.1 i r) (hh.1 r j)
  · intro i j
    rw [mul_inv_rev, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply]
    apply RationalFiniteAdeleIntegralSet.sum_fin_two_mem
    intro r
    exact RationalFiniteAdeleIntegralSet.mul_mem (hh.2 i r) (hg.2 r j)

theorem generalLinearTwoMatrixIntegral_inv
    {g : GeneralLinearTwoFiniteAdeleMatrixGroup}
    (hg : generalLinearTwoMatrixIntegral g) :
    generalLinearTwoMatrixIntegral g⁻¹ := by
  constructor
  · exact hg.2
  · simpa [generalLinearTwoMatrixIntegral] using! hg.1

/-- The matrix integral subgroup of `GL_2(A_f)`. -/
noncomputable def generalLinearTwoMatrixIntegralSubgroup :
    Subgroup GeneralLinearTwoFiniteAdeleMatrixGroup where
  carrier := {g | generalLinearTwoMatrixIntegral g}
  one_mem' := generalLinearTwoMatrixIntegral_one
  mul_mem' := by
    intro g h hg hh
    exact generalLinearTwoMatrixIntegral_mul hg hh
  inv_mem' := by
    intro g hg
    exact generalLinearTwoMatrixIntegral_inv hg

theorem generalLinearTwoPoint_entry
    (p : GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing)
    (i j : Fin 2) :
    (((affineGroupPointsMulEquiv (Fin 2) ℚ p :
        GeneralLinearTwoFiniteAdeleMatrixGroup) :
          Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) i j) =
      p (entry (Fin 2) ℚ i j) :=
  rfl

theorem generalLinearTwoPoint_inverse_entry
    (p : GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing)
    (i j : Fin 2) :
    ((((affineGroupPointsMulEquiv (Fin 2) ℚ p :
        GeneralLinearTwoFiniteAdeleMatrixGroup)⁻¹ :
          GeneralLinearTwoFiniteAdeleMatrixGroup) :
            Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) i j) =
      p (HopfAlgebra.antipode ℚ (entry (Fin 2) ℚ i j)) := by
  have h := congrArg
    (fun M : GeneralLinearTwoFiniteAdeleMatrixGroup =>
      ((M : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) i j))
    (map_inv (affineGroupPointsMulEquiv (Fin 2) ℚ) p)
  calc
    ((((affineGroupPointsMulEquiv (Fin 2) ℚ p :
        GeneralLinearTwoFiniteAdeleMatrixGroup)⁻¹ :
          GeneralLinearTwoFiniteAdeleMatrixGroup) :
            Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) i j)
        = (((affineGroupPointsMulEquiv (Fin 2) ℚ
              (p⁻¹) : GeneralLinearTwoFiniteAdeleMatrixGroup) :
                Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) i j) := h.symm
    _ = (p⁻¹ : GeneralLinearTwoFiniteAdeleGroup.Points
          RationalFiniteAdeleRing) (entry (Fin 2) ℚ i j) := rfl
    _ = p (HopfAlgebra.antipode ℚ (entry (Fin 2) ℚ i j)) := by
      rw [AffineGroupHopf.Points.inv_apply]

/-- The represented-point integral subgroup `GL_2(A_f)`. -/
noncomputable def generalLinearTwoFiniteAdeleIntegralLevel :
    Subgroup (GeneralLinearTwoFiniteAdeleGroup.Points
      RationalFiniteAdeleRing) :=
  Subgroup.comap
    (affineGroupPointsMulEquiv (Fin 2) ℚ).toMonoidHom
    generalLinearTwoMatrixIntegralSubgroup

theorem mem_generalLinearTwoFiniteAdeleIntegralLevel_iff
    (p : GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing) :
    p ∈ generalLinearTwoFiniteAdeleIntegralLevel ↔
      (∀ i j : Fin 2, p (entry (Fin 2) ℚ i j) ∈
        rationalFiniteAdeleIntegralSet) ∧
      (∀ i j : Fin 2,
        p (HopfAlgebra.antipode ℚ (entry (Fin 2) ℚ i j)) ∈
          rationalFiniteAdeleIntegralSet) := by
  change generalLinearTwoMatrixIntegral
      ((affineGroupPointsMulEquiv (Fin 2) ℚ) p) ↔ _
  simp [generalLinearTwoMatrixIntegral, generalLinearTwoPoint_entry,
    generalLinearTwoPoint_inverse_entry]

/-- The actual represented `GL_2(A_f)` integral subgroup is open for the
explicit evaluation topology. -/
theorem generalLinearTwoFiniteAdeleIntegralLevel_isOpen :
    @IsOpen
      (GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing)
      generalLinearTwoFiniteAdelePointTopology
      (generalLinearTwoFiniteAdeleIntegralLevel :
        Set (GeneralLinearTwoFiniteAdeleGroup.Points
          RationalFiniteAdeleRing)) := by
  letI : TopologicalSpace
      (GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing) :=
    generalLinearTwoFiniteAdelePointTopology
  rw [show
      (generalLinearTwoFiniteAdeleIntegralLevel :
        Set (GeneralLinearTwoFiniteAdeleGroup.Points
          RationalFiniteAdeleRing)) =
        {p |
          (∀ i j : Fin 2, p (entry (Fin 2) ℚ i j) ∈
            rationalFiniteAdeleIntegralSet) ∧
          (∀ i j : Fin 2,
            p (HopfAlgebra.antipode ℚ (entry (Fin 2) ℚ i j)) ∈
              rationalFiniteAdeleIntegralSet)} by
        ext p
        exact mem_generalLinearTwoFiniteAdeleIntegralLevel_iff p]
  -- Mathlib Dec 2026: a set of conjunctions no longer unfolds to an intersection by itself.
  rw [Set.setOf_and]
  apply IsOpen.inter
  · change IsOpen
      {p : GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing |
        ∀ i j : Fin 2, p (entry (Fin 2) ℚ i j) ∈
          rationalFiniteAdeleIntegralSet}
    rw [show
        {p : GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing |
          ∀ i j : Fin 2, p (entry (Fin 2) ℚ i j) ∈
            rationalFiniteAdeleIntegralSet} =
          (⋂ i : Fin 2, ⋂ j : Fin 2,
            {p : GeneralLinearTwoFiniteAdeleGroup.Points
                RationalFiniteAdeleRing |
              p (entry (Fin 2) ℚ i j) ∈
                rationalFiniteAdeleIntegralSet}) by
          ext p
          simp]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    exact rationalFiniteAdeleIntegralSet_isOpen.preimage
      (AffineGroupHopf.Points.evaluation_continuous
        GeneralLinearTwoFiniteAdeleGroup RationalFiniteAdeleRing
        (entry (Fin 2) ℚ i j))
  · change IsOpen
      {p : GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing |
        ∀ i j : Fin 2,
          p (HopfAlgebra.antipode ℚ (entry (Fin 2) ℚ i j)) ∈
            rationalFiniteAdeleIntegralSet}
    rw [show
        {p : GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing |
          ∀ i j : Fin 2,
            p (HopfAlgebra.antipode ℚ (entry (Fin 2) ℚ i j)) ∈
              rationalFiniteAdeleIntegralSet} =
          (⋂ i : Fin 2, ⋂ j : Fin 2,
            {p : GeneralLinearTwoFiniteAdeleGroup.Points
                RationalFiniteAdeleRing |
              p (HopfAlgebra.antipode ℚ (entry (Fin 2) ℚ i j)) ∈
                rationalFiniteAdeleIntegralSet}) by
          ext p
          simp]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    exact rationalFiniteAdeleIntegralSet_isOpen.preimage
      (AffineGroupHopf.Points.evaluation_continuous
        GeneralLinearTwoFiniteAdeleGroup RationalFiniteAdeleRing
        (HopfAlgebra.antipode ℚ (entry (Fin 2) ℚ i j)))

end VasiuICM
